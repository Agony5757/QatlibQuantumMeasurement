module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Time-Domain Field Correlation Tomography of Multimode Quantum States

Formalization of Hubenschmid and Burkard,
*Time-domain field correlation measurements enable tomography of highly multimode quantum states
of light*, arXiv:2506.10483v1 (2025).

## Contents
1. **Waveplate Linearity & Repaired SVD Covariance Reconstruction (`c001`)**:
   - Waveplate polarization-mixing linearity condition $|w_1|^2 - |w_2|^2 = 0$, exact rotation angle
     $\theta(\Phi)$ and effective phase $\varphi'(\Phi)$ (Eqs. (14)–(15), (45)–(50)) with half-wave
     ($\Phi = \pi$) and quarter-wave ($\Phi = \pi/2$) specializations;
   - Exact correlation matrix identity Eq. (6)
     $\mathrm{corr} = Z_{\mathrm{LO}}^\mathsf{T} \mathrm{cov}_{\hat{\rho}} Z_{\mathrm{LO}} -
      Z_{\mathrm{LO}}^\mathsf{T} \mathrm{cov}_{\mathrm{vac}} Z_{\mathrm{LO}}$;
   - Exact **repaired** SVD pseudoinverse covariance reconstruction theorem (repairing Eq. (7)):
     $P\,\mathrm{cov}_{\hat{\rho}, U}\,P = (V\Sigma^+)^\mathsf{T}\mathrm{corr}(V\Sigma^+) + \frac{1}{2}P$
     in the orthogonalized basis (and $U P U^\mathsf{T} \mathrm{cov}_{\hat{\rho}} U P U^\mathsf{T} =
     U (V\Sigma^+)^\mathsf{T}\mathrm{corr}(V\Sigma^+) U^\mathsf{T} + \frac{1}{2} U P U^\mathsf{T}$
     in the original basis), with reconstructed phase-space dimension bound
     $\mathrm{Tr}(P) \le \min(d, 2N)$.
2. **Symplectic Generators, Normality Obstruction & Real Schur Truncation (`c002`)**:
   - Exact symplectic Lie-algebra identities $G_{\Delta t}^\mathsf{T} \Omega + \Omega G_{\Delta t} = 0$
     and $G_{\mathrm{NL}}^\mathsf{T} \Omega + \Omega G_{\mathrm{NL}} = 0$ (Eqs. (19), (24), (62), (92));
   - Lie-group symplectic preservation: every solution of $M'(t) = G M(t)$, $M(0) = I$ with
     $G^\mathsf{T}\Omega + \Omega G = 0$ satisfies $M(t)^\mathsf{T} \Omega M(t) = \Omega$;
   - Exact normality commutator Eq. (102) $[G_{\mathrm{NL}}, G_{\mathrm{NL}}^\mathsf{T}] =
     2\operatorname{diag}([S, B], -[S, B])$, characterizing normality by $[S, B] = 0$, with an
     explicit non-normal witness;
   - Exact $4 \times 4$ real Schur block $T_{\mathrm{NL,trunc}}$ Eq. (103): symplectic Lie-algebra
     condition and closed-form symplectic matrix exponential.
3. **Time-Local Squeezed vs Thermal Degeneracy & Gaussian Measures (`c003`)**:
   - Single-mode squeezed vacuum time-local signal Eq. (124), squeezing ratio Eq. (125), exact
     quadrature-overlap extraction Eq. (126), and pseudoinverse recovery Eq. (127);
   - Exact thermal / isotropic ($\sigma_x = \sigma_p$) phase-invariance degeneracy Eq. (128)/(130)
     vs two-time correlation phase sensitivity Eq. (131);
   - Exact bosonic entropy function Eq. (26) ($s(1) = 0$, strictly increasing and positive for
     $x > 1$) and logarithmic negativity Eq. (27) ($L \ge 0$, $L > 0 \iff \min \tilde{\nu}_i < 1$).
4. **Non-Gaussian Fock Joint Statistics, Schur Complement, Exact Laguerre–Gaussian Integral &
   Repaired Binomial Husimi Mixture (`c004`)**:
   - Exact block Schur complement completing-the-square identity (Eqs. (155)–(158));
   - Exact 2D Laguerre–Gaussian integral identity Eq. (35)/(159)/(160) proved for **all** $n \in \mathbb{N}$
     via Chu–Vandermonde factorization $L_n^{(0)}(x + y) = \sum_{i=0}^n L_i^{(-1/2)}(x) L_{n-i}^{(-1/2)}(y)$
     and exact 1D Gaussian–Laguerre integration;
   - Exact **repaired** equal-singular-value ($\sigma_x = \sigma_p = \sigma$) binomial Husimi
     mixture identity (repairing Eq. (162) with the exact exponent $(u_x^2 + u_p^2)/\sigma^2$) and
     pure Fock limit $\sigma \to 4 \implies p \to 1 \implies \mathrm{bin}(k; 1, n) = \delta_{k,n}$.
5. **Confirmed Source Errata (`e001`–`e003`, strictly separated from claim proofs)**:
   - `e001`: Counterexample to Eq. (7)'s $+\frac{1}{2} U P U^\mathsf{T}$ vacuum term;
   - `e002`: Counterexample to Eq. (1)'s unnormalized Gaussian Wigner function (missing $(2\pi)^{i_{\max}}$);
   - `e003`: Counterexample to Eq. (162)'s wrong extra exponent $(u_x^2 + u_p^2)/(4\sigma^2)$ vs exact
     $(u_x^2 + u_p^2)/\sigma^2$.
-/

namespace QatlibQuantumMeasurement.Papers.TimeCorrTomo25.CorrelationTomography

open Complex Matrix Real MeasureTheory Filter Topology

/-! ### Section 1: Waveplate Linearity & Repaired SVD Reconstruction (`c001`) -/

/-- Waveplate Jones-matrix entry $w_1(\Phi, \theta) = \cos(\Phi/2) - i \sin(\Phi/2)\cos(2\theta)$
from Supplementary Sec. VII Eq. (45). -/
public noncomputable def waveplateW1 (Φ θ : ℝ) : ℂ :=
  (Real.cos (Φ / 2) : ℂ) - Complex.I * ((Real.sin (Φ / 2) * Real.cos (2 * θ) : ℝ) : ℂ)

/-- Waveplate Jones-matrix entry $w_2(\Phi, \theta) = -i \sin(\Phi/2)\sin(2\theta)$
from Supplementary Sec. VII Eq. (46). -/
public noncomputable def waveplateW2 (Φ θ : ℝ) : ℂ :=
  -Complex.I * ((Real.sin (Φ / 2) * Real.sin (2 * θ) : ℝ) : ℂ)

/-- Linearity-enforcing waveplate rotation angle
$\theta(\Phi) = \frac{1}{2}\arccos\sqrt{\frac{1 - 2\cos^2(\Phi/2)}{2\sin^2(\Phi/2)}}$
from Methods Eq. (15) and Supplementary Eq. (49). -/
public noncomputable def waveplateAngle (Φ : ℝ) : ℝ :=
  (1 / 2) * Real.arccos (√((1 - 2 * Real.cos (Φ / 2) ^ 2) / (2 * Real.sin (Φ / 2) ^ 2)))

/-- Effective homodyne phase shift
$\varphi'(\Phi) = -\arctan\sqrt{\frac{2\cos^2(\Phi/2)}{1 - 2\cos^2(\Phi/2)}}$
from Methods Eq. (14) and Supplementary Eq. (50). -/
public noncomputable def waveplatePhase (Φ : ℝ) : ℝ :=
  -Real.arctan (√(2 * Real.cos (Φ / 2) ^ 2 / (1 - 2 * Real.cos (Φ / 2) ^ 2)))

/-- Diagonal singular-value matrix $\Sigma \in \mathbb{R}^{d \times m}$ with diagonal entries
$\sigma_k$ for $k < \min(d, m)$. -/
public def rectDiagMatrix {d m : ℕ} (σ : ℕ → ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then σ (i : ℕ) else 0

/-- Moore–Penrose pseudoinverse $\Sigma^+ \in \mathbb{R}^{m \times d}$ of `rectDiagMatrix σ`. -/
public noncomputable def rectDiagPinv {d m : ℕ} (σ : ℕ → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then (if σ (i : ℕ) = 0 then 0 else (σ (i : ℕ))⁻¹) else 0

/-- **Claim `c001` (Waveplate Linearity, Correlation Matrix Relation, and Repaired SVD
Covariance Reconstruction, Eqs. (6)–(7), (14)–(15), (45)–(50))**:
1. **Waveplate linearity (Eqs. (14)–(15), (45)–(50))**: For any $\Phi \in (\pi/2, \pi]$ and
   $\theta = \mathrm{waveplateAngle}(\Phi)$, the quadratic terms vanish identically
   ($\|w_1\|^2 - \|w_2\|^2 = 0$), $w_2 = -i/\sqrt{2}$, and the linear interference coefficients
   satisfy $w_1^*(w_2 - w_2^*) = e^{i\varphi'(\Phi)}$ and $w_1(w_2^* - w_2) = e^{-i\varphi'(\Phi)}$;
   moreover, for a half-wave plate ($\Phi = \pi$) $\theta = \pi/8, \varphi' = 0$ and for a
   quarter-wave plate ($\Phi = \pi/2$) $\theta = \pi/4, w_1^*(w_2 - w_2^*) = -i$.
2. **Repaired SVD covariance reconstruction (Eqs. (6)–(7))**: Let $Z_{\mathrm{LO}} = U \Sigma V^\mathsf{T}$
   with orthogonal $U \in O(d)$, $V \in O(m)$, diagonal $\Sigma = \mathrm{rectDiagMatrix}(\sigma)$,
   pseudoinverse $\Sigma^+ = \mathrm{rectDiagPinv}(\sigma)$, projector $P = \Sigma \Sigma^+$, and
   $\mathrm{cov}_{\hat{\rho}, U} = U^\mathsf{T} \mathrm{cov}_{\hat{\rho}} U$.
   For $\mathrm{corr} = Z_{\mathrm{LO}}^\mathsf{T} \mathrm{cov}_{\hat{\rho}} Z_{\mathrm{LO}} -
   Z_{\mathrm{LO}}^\mathsf{T} (\frac{1}{2} I_d) Z_{\mathrm{LO}}$ (Eq. (6)):
   - $P^\mathsf{T} = P$, $P^2 = P$, and $\mathrm{Tr}(P) \le \min(d, m)$ (bounding the
     reconstructable phase-space dimension by $2N$ for $N$ time delays and two waveplate settings);
   - In the orthogonalized $U$-basis (repairing Eq. (7)'s $+\frac{1}{2} U P U^\mathsf{T}$):
     $P\,\mathrm{cov}_{\hat{\rho}, U}\,P = (V \Sigma^+)^\mathsf{T} \mathrm{corr}\, (V \Sigma^+) + \frac{1}{2} P$;
   - In the original basis:
     $(U P U^\mathsf{T})\,\mathrm{cov}_{\hat{\rho}}\,(U P U^\mathsf{T}) =
     U (V \Sigma^+)^\mathsf{T} \mathrm{corr}\, (V \Sigma^+) U^\mathsf{T} + \frac{1}{2} U P U^\mathsf{T}$. -/
public theorem waveplate_linearity_and_repaired_svd_reconstruction_eq2_eq7 :
    (∀ Φ : ℝ, Real.pi / 2 < Φ → Φ ≤ Real.pi →
      let θ := waveplateAngle Φ
      let φ' := waveplatePhase Φ
      let w1 := waveplateW1 Φ θ
      let w2 := waveplateW2 Φ θ
      Complex.normSq w1 - Complex.normSq w2 = 0 ∧
      w2 = -Complex.I * ((1 / √2 : ℝ) : ℂ) ∧
      star w1 * (w2 - star w2) = Complex.exp (Complex.I * (φ' : ℂ)) ∧
      w1 * (star w2 - w2) = Complex.exp (-Complex.I * (φ' : ℂ))) ∧
    (waveplateAngle Real.pi = Real.pi / 8 ∧ waveplatePhase Real.pi = 0 ∧
      waveplateAngle (Real.pi / 2) = Real.pi / 4 ∧
      star (waveplateW1 (Real.pi / 2) (Real.pi / 4)) *
        (waveplateW2 (Real.pi / 2) (Real.pi / 4) - star (waveplateW2 (Real.pi / 2) (Real.pi / 4))) =
        -Complex.I) ∧
    (∀ {d m : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
      (σ : ℕ → ℝ) (covρ : Matrix (Fin d) (Fin d) ℝ),
      U.transpose * U = 1 → V.transpose * V = 1 →
      let Sm : Matrix (Fin d) (Fin m) ℝ := rectDiagMatrix σ
      let Sp : Matrix (Fin m) (Fin d) ℝ := rectDiagPinv σ
      let ZLO := U * Sm * V.transpose
      let corr := ZLO.transpose * covρ * ZLO - ZLO.transpose * ((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) * ZLO
      let P := Sm * Sp
      let covU := U.transpose * covρ * U
      P.transpose = P ∧ P * P = P ∧ P.trace ≤ (min d m : ℝ) ∧
      P * covU * P = (V * Sp).transpose * corr * (V * Sp) + (1 / 2 : ℝ) • P ∧
      (U * P * U.transpose) * covρ * (U * P * U.transpose) =
        U * ((V * Sp).transpose * corr * (V * Sp)) * U.transpose +
          (1 / 2 : ℝ) • (U * P * U.transpose)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Φ hΦ1 hΦ2
    set c := Real.cos (Φ / 2)
    set s := Real.sin (Φ / 2)
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Φ / 2)
    have hΦ_h1 : Real.pi / 4 < Φ / 2 := by linarith
    have hΦ_h2 : Φ / 2 ≤ Real.pi / 2 := by linarith
    have hc_nn : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hΦ_h2⟩
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hc_lt_s : c < s := by
      -- On (π/4, π/2], cos(x) < cos(π/4) = √2/2 = sin(π/4) < sin(x)
      have hc1 : c < Real.cos (Real.pi / 4) :=
        Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hΦ_h1
      have hs1 : Real.sin (Real.pi / 4) < s :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hΦ_h2⟩ hΦ_h1
      rw [Real.cos_pi_div_four] at hc1
      rw [Real.sin_pi_div_four] at hs1
      linarith
    have h1m2c2 : 0 < 1 - 2 * c ^ 2 := by nlinarith
    have harg_le : (1 - 2 * c ^ 2) / (2 * s ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have harg_nn : 0 ≤ (1 - 2 * c ^ 2) / (2 * s ^ 2) := by positivity
    set r := √((1 - 2 * c ^ 2) / (2 * s ^ 2))
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_le1 : r ≤ 1 := by
      calc r ≤ √1 := Real.sqrt_le_sqrt harg_le
        _ = 1 := Real.sqrt_one
    have hrsq : r ^ 2 = (1 - 2 * c ^ 2) / (2 * s ^ 2) := Real.sq_sqrt harg_nn
    have h2θ : 2 * waveplateAngle Φ = Real.arccos r := by unfold waveplateAngle; ring
    have hcos2θ : Real.cos (2 * waveplateAngle Φ) = r := by
      rw [h2θ, Real.cos_arccos (by linarith) hr_le1]
    have hsin2θ : Real.sin (2 * waveplateAngle Φ) = √(1 - r ^ 2) := by
      rw [h2θ, Real.sin_arccos]
    have h1mr2 : 1 - r ^ 2 = 1 / (2 * s ^ 2) := by
      rw [hrsq]; field_simp [hs_pos.ne']; nlinarith
    have hs_sin2θ : s * Real.sin (2 * waveplateAngle Φ) = 1 / √2 := by
      rw [hsin2θ, h1mr2, one_div, Real.sqrt_inv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq hs_pos.le]
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne']
    have hs_cos2θ : s * Real.cos (2 * waveplateAngle Φ) = √((1 - 2 * c ^ 2) / 2) := by
      rw [hcos2θ]
      have hsub : (1 - 2 * c ^ 2) / (2 * s ^ 2) = ((1 - 2 * c ^ 2) / 2) / s ^ 2 := by ring
      rw [show r = √(((1 - 2 * c ^ 2) / 2) / s ^ 2) by simp only [r, hsub],
        Real.sqrt_div (by linarith), Real.sqrt_sq hs_pos.le]
      field_simp [hs_pos.ne']
    have hw2_eq : waveplateW2 Φ (waveplateAngle Φ) = -Complex.I * ((1 / √2 : ℝ) : ℂ) := by
      unfold waveplateW2; congr 1; exact_mod_cast hs_sin2θ
    have hnorm_diff : Complex.normSq (waveplateW1 Φ (waveplateAngle Φ)) -
        Complex.normSq (waveplateW2 Φ (waveplateAngle Φ)) = 0 := by
      rw [hw2_eq]
      unfold waveplateW1
      have hre1 : (waveplateW1 Φ (waveplateAngle Φ)).re = c := by
        unfold waveplateW1
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, c]
        ring
      have him1 : (waveplateW1 Φ (waveplateAngle Φ)).im = -√((1 - 2 * c ^ 2) / 2) := by
        unfold waveplateW1
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, s, hs_cos2θ]
        ring
      have hre2 : (-Complex.I * ((1 / √2 : ℝ) : ℂ)).re = 0 := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have him2 : (-Complex.I * ((1 / √2 : ℝ) : ℂ)).im = -(1 / √2) := by
        simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      change Complex.normSq (waveplateW1 Φ (waveplateAngle Φ)) -
          Complex.normSq (-Complex.I * ((1 / √2 : ℝ) : ℂ)) = 0
      rw [Complex.normSq_apply, Complex.normSq_apply, hre1, him1, hre2, him2]
      have hsq1 : √((1 - 2 * c ^ 2) / 2) * √((1 - 2 * c ^ 2) / 2) = (1 - 2 * c ^ 2) / 2 :=
        Real.mul_self_sqrt (by linarith)
      have hsq2 : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      linarith
    -- Compute exp(i φ')
    set t := √(2 * c ^ 2 / (1 - 2 * c ^ 2))
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have htsq : t ^ 2 = 2 * c ^ 2 / (1 - 2 * c ^ 2) := Real.sq_sqrt (by positivity)
    have h1pt2 : 1 + t ^ 2 = 1 / (1 - 2 * c ^ 2) := by
      rw [htsq]; field_simp [h1m2c2.ne']; ring
    have hcos_φ' : Real.cos (waveplatePhase Φ) = √(1 - 2 * c ^ 2) := by
      unfold waveplatePhase
      rw [Real.cos_neg, Real.cos_arctan, h1pt2, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
        Real.sqrt_one, one_div, one_div, inv_inv]
    have hsin_φ' : Real.sin (waveplatePhase Φ) = -√2 * c := by
      unfold waveplatePhase
      rw [Real.sin_neg, Real.sin_arctan, h1pt2, one_div, Real.sqrt_inv, div_inv_eq_mul]
      have : t * √(1 - 2 * c ^ 2) = √2 * c := by
        simp only [t]
        rw [Real.sqrt_div (by positivity), div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1m2c2).ne',
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hc_nn]
      linarith
    have hprod1 : star (waveplateW1 Φ (waveplateAngle Φ)) *
        (waveplateW2 Φ (waveplateAngle Φ) - star (waveplateW2 Φ (waveplateAngle Φ))) =
        Complex.exp (Complex.I * (waveplatePhase Φ : ℂ)) := by
      rw [hw2_eq, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hcos_φ', hsin_φ']
      unfold waveplateW1
      have hre : (star ((c : ℂ) - Complex.I * ((s * Real.cos (2 * waveplateAngle Φ) : ℝ) : ℂ)) *
          (-Complex.I * ((1 / √2 : ℝ) : ℂ) - star (-Complex.I * ((1 / √2 : ℝ) : ℂ)))).re =
          √(1 - 2 * c ^ 2) := by
        rw [hs_cos2θ]
        simp only [star_sub, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_I, neg_neg, Complex.mul_re, Complex.sub_re,
          Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, mul_zero, zero_mul,
          zero_sub, zero_add, one_mul, neg_zero]
        have : √((1 - 2 * c ^ 2) / 2) * (1 / √2 + 1 / √2) = √(1 - 2 * c ^ 2) := by
          rw [Real.sqrt_div (by linarith)]
          have h2ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have h2sq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp [h2ne]; linarith
        linarith
      have him : (star ((c : ℂ) - Complex.I * ((s * Real.cos (2 * waveplateAngle Φ) : ℝ) : ℂ)) *
          (-Complex.I * ((1 / √2 : ℝ) : ℂ) - star (-Complex.I * ((1 / √2 : ℝ) : ℂ)))).im =
          -√2 * c := by
        rw [hs_cos2θ]
        simp only [star_sub, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_I, neg_neg, Complex.mul_re, Complex.sub_re,
          Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, mul_zero, zero_mul,
          sub_zero, add_zero, zero_sub, zero_add, one_mul, neg_zero]
        have h2ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have h2sq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [h2ne]; nlinarith
      apply Complex.ext
      · rw [hre]; simp
      · rw [him]; simp
    have hprod2 : waveplateW1 Φ (waveplateAngle Φ) *
        (star (waveplateW2 Φ (waveplateAngle Φ)) - waveplateW2 Φ (waveplateAngle Φ)) =
        Complex.exp (-Complex.I * (waveplatePhase Φ : ℂ)) := by
      have hconj := congr_arg star hprod1
      simp only [star_mul', star_sub, star_star] at hconj
      have hexp_conj : star (Complex.exp (Complex.I * (waveplatePhase Φ : ℂ))) =
          Complex.exp (-Complex.I * (waveplatePhase Φ : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp
      rw [hexp_conj] at hconj
      simpa [mul_comm] using hconj
    exact ⟨hnorm_diff, hw2_eq, hprod1, hprod2⟩
  · -- Specializations: half-wave plate (Φ = π) and quarter-wave plate (Φ = π/2)
    have hang_pi : waveplateAngle Real.pi = Real.pi / 8 := by
      unfold waveplateAngle
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      have h1 : √((1 - 2 * (0 : ℝ) ^ 2) / (2 * (1 : ℝ) ^ 2)) = √2 / 2 := by
        have h2 : (1 - 2 * (0 : ℝ) ^ 2) / (2 * (1 : ℝ) ^ 2) = 1 / 2 := by norm_num
        rw [h2, one_div, Real.sqrt_inv]
        have h2ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have h2sq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [h2ne]; linarith
      have harc : Real.arccos (√2 / 2) = Real.pi / 4 := by
        rw [← Real.cos_pi_div_four, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      rw [h1, harc]; ring
    have hph_pi : waveplatePhase Real.pi = 0 := by
      unfold waveplatePhase
      rw [Real.cos_pi_div_two]; simp
    have hang_pi2 : waveplateAngle (Real.pi / 2) = Real.pi / 4 := by
      unfold waveplateAngle
      have hpi4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
      rw [hpi4, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h0 : (1 - 2 * (√2 / 2) ^ 2) / (2 * (√2 / 2) ^ 2) = 0 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h0, Real.sqrt_zero, Real.arccos_zero]; ring
    have hqwp : star (waveplateW1 (Real.pi / 2) (Real.pi / 4)) *
        (waveplateW2 (Real.pi / 2) (Real.pi / 4) - star (waveplateW2 (Real.pi / 2) (Real.pi / 4))) =
        -Complex.I := by
      unfold waveplateW1 waveplateW2
      have h1 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
      have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      rw [h1, h2, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [mul_zero, Complex.ofReal_zero, sub_zero, mul_one, star_neg, star_mul',
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg]
      apply Complex.ext <;> simp
      have hsq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    exact ⟨hang_pi, hph_pi, hang_pi2, hqwp⟩
  · -- Repaired SVD covariance reconstruction (Eq. (6) → repaired Eq. (7))
    intro d m U V σ covρ hU hV
    set Sm : Matrix (Fin d) (Fin m) ℝ := rectDiagMatrix σ
    set Sp : Matrix (Fin m) (Fin d) ℝ := rectDiagPinv σ
    set ZLO := U * Sm * V.transpose
    set corr := ZLO.transpose * covρ * ZLO -
      ZLO.transpose * ((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) * ZLO
    set P := Sm * Sp
    set covU := U.transpose * covρ * U
    have hP_entry : ∀ i j : Fin d,
        P i j = if i = j then (if (i : ℕ) < m ∧ σ (i : ℕ) ≠ 0 then 1 else 0) else 0 := by
      intro i j
      simp only [P, Sm, Sp, rectDiagMatrix, rectDiagPinv, Matrix.mul_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        by_cases him : (i : ℕ) < m
        · set k : Fin m := ⟨i, him⟩
          rw [Finset.sum_eq_single k]
          · simp only [k, ite_true]
            by_cases hσ : σ (i : ℕ) = 0
            · simp [hσ]
            · simp [hσ, him]
          · intro b _ hbk
            have hne : (i : ℕ) ≠ (b : ℕ) := fun h => hbk (Fin.ext h.symm)
            simp [hne]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · have hzero : ∀ b : Fin m, (i : ℕ) ≠ (b : ℕ) := fun b h => him (h ▸ b.isLt)
          simp [him, hzero]
      · simp only [hij, ite_false]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hib : (i : ℕ) = (b : ℕ)
        · have hbj : (b : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext (hib.trans h))
          simp [hbj]
        · simp [hib]
    have hP_symm : P.transpose = P := by
      ext i j; simp only [Matrix.transpose_apply, hP_entry]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    have hP_idem : P * P = P := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [hP_entry, ite_true]
        by_cases hij : i = j
        · subst hij; simp only [ite_true]; split_ifs <;> norm_num
        · simp [hij]
      · intro k _ hki; simp [hP_entry, hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hP_trace : P.trace ≤ (min d m : ℝ) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      have h1 : ∑ i : Fin d, P i i ≤ ∑ i : Fin d, (if (i : ℕ) < m then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hP_entry i i]; simp only [ite_true]
        by_cases him : (i : ℕ) < m <;> by_cases hσ : σ (i : ℕ) = 0 <;> simp [him, hσ]
      have hcard : (Finset.univ.filter fun i : Fin d => (i : ℕ) < m).card = min d m := by
        have hbij : (Finset.univ.filter fun i : Fin d => (i : ℕ) < m).card =
            (Finset.range (min d m)).card := by
          refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            rw [Finset.mem_range]
            exact lt_min i.isLt hi.2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_range] at hk
            refine ⟨⟨k, lt_of_lt_of_le hk (min_le_left _ _)⟩, ?_, rfl⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, lt_of_lt_of_le hk (min_le_right _ _)⟩
        rw [hbij, Finset.card_range]
      have hsum_eq : ∑ i : Fin d, (if (i : ℕ) < m then (1 : ℝ) else 0) = (min d m : ℝ) := by
        calc ∑ i : Fin d, (if (i : ℕ) < m then (1 : ℝ) else 0)
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < m), (1 : ℝ) :=
              (Finset.sum_filter _ _).symm
          _ = ((Finset.univ.filter (fun i : Fin d => (i : ℕ) < m)).card : ℝ) := by simp
          _ = (min d m : ℝ) := by rw [hcard, Nat.cast_min]
      linarith
    have hSpS : Sp.transpose * Sm.transpose = P := by
      rw [← Matrix.transpose_mul, hP_symm]
    -- Key algebraic reduction of (V Σ^+)^T corr (V Σ^+)
    have hcorr_red : (V * Sp).transpose * corr * (V * Sp) = P * covU * P - (1 / 2 : ℝ) • P := by
      have hZ_left : (V * Sp).transpose * ZLO.transpose = P * U.transpose := by
        simp only [ZLO, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        calc Sp.transpose * (V.transpose * (V * (Sm.transpose * U.transpose)))
            = Sp.transpose * ((V.transpose * V) * (Sm.transpose * U.transpose)) := by
                simp only [Matrix.mul_assoc]
          _ = (Sp.transpose * Sm.transpose) * U.transpose := by
                rw [hV, Matrix.one_mul, Matrix.mul_assoc]
          _ = P * U.transpose := by rw [hSpS]
      have hZ_right : ZLO * (V * Sp) = U * P := by
        simp only [ZLO, Matrix.mul_assoc]
        calc U * (Sm * (V.transpose * (V * Sp)))
            = U * (Sm * ((V.transpose * V) * Sp)) := by simp only [Matrix.mul_assoc]
          _ = U * (Sm * Sp) := by rw [hV, Matrix.one_mul]
          _ = U * P := rfl
      simp only [corr, Matrix.mul_sub, Matrix.sub_mul]
      have hterm1 : (V * Sp).transpose * (ZLO.transpose * covρ * ZLO) * (V * Sp) = P * covU * P := by
        calc (V * Sp).transpose * (ZLO.transpose * covρ * ZLO) * (V * Sp)
            = ((V * Sp).transpose * ZLO.transpose) * covρ * (ZLO * (V * Sp)) := by
                simp only [Matrix.mul_assoc]
          _ = (P * U.transpose) * covρ * (U * P) := by rw [hZ_left, hZ_right]
          _ = P * covU * P := by simp only [covU, Matrix.mul_assoc]
      have hterm2 : (V * Sp).transpose *
          (ZLO.transpose * ((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) * ZLO) * (V * Sp) =
          (1 / 2 : ℝ) • P := by
        calc (V * Sp).transpose *
              (ZLO.transpose * ((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) * ZLO) * (V * Sp)
            = ((V * Sp).transpose * ZLO.transpose) *
                ((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) * (ZLO * (V * Sp)) := by
                simp only [Matrix.mul_assoc]
          _ = (P * U.transpose) * ((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) * (U * P) := by
                rw [hZ_left, hZ_right]
          _ = (1 / 2 : ℝ) • (P * (U.transpose * U) * P) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = (1 / 2 : ℝ) • P := by rw [hU, Matrix.mul_one, hP_idem]
      rw [hterm1, hterm2]
    have hrecon_U : P * covU * P = (V * Sp).transpose * corr * (V * Sp) + (1 / 2 : ℝ) • P := by
      rw [hcorr_red, sub_add_cancel]
    have hrecon_orig : (U * P * U.transpose) * covρ * (U * P * U.transpose) =
        U * ((V * Sp).transpose * corr * (V * Sp)) * U.transpose +
          (1 / 2 : ℝ) • (U * P * U.transpose) := by
      calc (U * P * U.transpose) * covρ * (U * P * U.transpose)
          = U * (P * covU * P) * U.transpose := by simp only [covU, Matrix.mul_assoc]
        _ = U * ((V * Sp).transpose * corr * (V * Sp) + (1 / 2 : ℝ) • P) * U.transpose := by
              rw [hrecon_U]
        _ = U * ((V * Sp).transpose * corr * (V * Sp)) * U.transpose +
              (1 / 2 : ℝ) • (U * P * U.transpose) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact ⟨hP_symm, hP_idem, hP_trace, hrecon_U, hrecon_orig⟩

/-! ### Section 2: Symplectic Generators, Normality Obstruction & Real Schur Block (`c002`) -/

/-- Canonical symplectic form $\Omega = \begin{pmatrix} 0 & I_m \\ -I_m & 0 \end{pmatrix}$
on $\mathbb{R}^{2m}$ from Supplementary Eq. (62). -/
public def symplecticForm (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Free-field time-delay symplectic generator $G_{\Delta t} = \Delta t \begin{pmatrix} 0 & \tilde{\omega} \\ -\tilde{\omega} & 0 \end{pmatrix}$
from Methods Eq. (19). -/
public def delayGenerator {m : ℕ} (Δt : ℝ) (ωMat : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Δt • Matrix.fromBlocks 0 ωMat (-ωMat) 0

/-- Nonlinear crystal symplectic generator $G_{\mathrm{NL}} = \begin{pmatrix} -R_S + R_B & I_S - I_B \\ I_S + I_B & R_S + R_B \end{pmatrix}$
from Methods Eq. (24) and Supplementary Eq. (92). -/
public def nonlinearGenerator {m : ℕ} (RS IS RB IB : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-(RS - RB)) (IS - IB) (IS + IB) (RS + RB)

/-- Truncated $4 \times 4$ real Schur block $T_{\mathrm{NL,trunc}}$ from Supplementary Eq. (103),
indexed by `Fin 2 ⊕ Fin 2`. -/
public def truncatedSchurBlock (a b c : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks !![a, -b; c, a] 0 0 !![-a, -c; b, -a]

/-- Closed-form matrix exponential $\exp(\alpha T_{\mathrm{NL,trunc}})$ of the $4 \times 4$
truncated Schur block (Eq. (103)) for $b, c > 0$, with $\delta = \alpha\sqrt{bc}$ and
$\gamma = \sqrt{b/c}$. -/
public noncomputable def truncatedSchurExp (a b c α : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let δ := α * √(b * c)
  let γ := √(b / c)
  Matrix.fromBlocks
    (Real.exp (a * α) • !![Real.cos δ, -γ * Real.sin δ; γ⁻¹ * Real.sin δ, Real.cos δ])
    0 0
    (Real.exp (-a * α) • !![Real.cos δ, -γ⁻¹ * Real.sin δ; γ * Real.sin δ, Real.cos δ])

/-- **Claim `c002` (Symplectic Generators, Lie-Group Preservation, Normality Obstruction,
and Real Schur Truncation, Eqs. (19), (24), (62)–(64), (92)–(94), (102)–(103))**:
1. **Symplectic Lie-algebra membership**: Both $G_{\Delta t}$ (for symmetric $\tilde{\omega}$)
   and $G_{\mathrm{NL}}$ (for symmetric $R_S, I_S, I_B$ and antisymmetric $R_B$) satisfy
   $G^\mathsf{T} \Omega + \Omega G = 0$.
2. **Lie-group symplectic preservation**: Any differentiable $1$-parameter flow
   $M : \mathbb{R} \to M_{2m}(\mathbb{R})$ solving $M'(t) = G M(t)$ with $M(0) = I$ and
   $G^\mathsf{T} \Omega + \Omega G = 0$ satisfies $M(t)^\mathsf{T} \Omega M(t) = \Omega$ for all $t$.
3. **Normality obstruction (Eq. (102))**: For real $S = S^\mathsf{T}$ and $B = -B^\mathsf{T}$,
   the commutator $[G_{\mathrm{NL}}, G_{\mathrm{NL}}^\mathsf{T}] = 2\operatorname{diag}([S, B], -[S, B])$,
   so $G_{\mathrm{NL}}$ is normal iff $[S, B] = 0$; moreover, there exist real $2 \times 2$
   $S = S^\mathsf{T}$ and $B = -B^\mathsf{T}$ with $[S, B] \neq 0$ (obstructing orthogonal diagonalization).
4. **Truncated $4 \times 4$ Schur block (Eq. (103))**: $T_{\mathrm{NL,trunc}}$ satisfies
   $T^\mathsf{T}\Omega + \Omega T = 0$, and for $b, c > 0$, `truncatedSchurExp a b c α` starts
   at $I_4$, solves the exact matrix ODE $M'(\alpha) = T_{\mathrm{NL,trunc}} M(\alpha)$, and is
   symplectic for every $\alpha \in \mathbb{R}$. -/
public theorem symplectic_generators_normality_obstruction_and_schur_block_eq19_eq24_eq102_eq103 :
    (∀ {m : ℕ} (Δt : ℝ) (ωMat : Matrix (Fin m) (Fin m) ℝ),
      ωMat.transpose = ωMat →
      (delayGenerator Δt ωMat).transpose * symplecticForm m +
        symplecticForm m * delayGenerator Δt ωMat = 0) ∧
    (∀ {m : ℕ} (RS IS RB IB : Matrix (Fin m) (Fin m) ℝ),
      RS.transpose = RS → IS.transpose = IS → RB.transpose = -RB → IB.transpose = IB →
      (nonlinearGenerator RS IS RB IB).transpose * symplecticForm m +
        symplecticForm m * nonlinearGenerator RS IS RB IB = 0) ∧
    (∀ {m : ℕ} (G : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
      (M : ℝ → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ),
      G.transpose * symplecticForm m + symplecticForm m * G = 0 →
      M 0 = 1 →
      (∀ t i j, HasDerivAt (fun s => M s i j) ((G * M t) i j) t) →
      ∀ t, (M t).transpose * symplecticForm m * M t = symplecticForm m) ∧
    (∀ {m : ℕ} (S B : Matrix (Fin m) (Fin m) ℝ),
      S.transpose = S → B.transpose = -B →
      let G := nonlinearGenerator S 0 B 0
      G * G.transpose - G.transpose * G =
        (2 : ℝ) • Matrix.fromBlocks (S * B - B * S) 0 0 (-(S * B - B * S))) ∧
    (∃ S B : Matrix (Fin 2) (Fin 2) ℝ,
      S.transpose = S ∧ B.transpose = -B ∧ S * B - B * S ≠ 0) ∧
    (∀ a b c : ℝ,
      (truncatedSchurBlock a b c).transpose * symplecticForm 2 +
        symplecticForm 2 * truncatedSchurBlock a b c = 0 ∧
      (0 < b → 0 < c →
        truncatedSchurExp a b c 0 = 1 ∧
        (∀ α i j, HasDerivAt (fun s => truncatedSchurExp a b c s i j)
          ((truncatedSchurBlock a b c * truncatedSchurExp a b c α) i j) α) ∧
        (∀ α, (truncatedSchurExp a b c α).transpose * symplecticForm 2 *
          truncatedSchurExp a b c α = symplecticForm 2))) := by
  -- Helper proof of Lie-group symplectic preservation used both generally and for Schur block
  have hlie : ∀ {m : ℕ} (G : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
      (M : ℝ → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ),
      G.transpose * symplecticForm m + symplecticForm m * G = 0 →
      M 0 = 1 →
      (∀ t i j, HasDerivAt (fun s => M s i j) ((G * M t) i j) t) →
      ∀ t, (M t).transpose * symplecticForm m * M t = symplecticForm m := by
    intro m G M hG hM0 hMd t
    ext i j
    set f : ℝ → ℝ := fun s => ((M s).transpose * symplecticForm m * M s) i j
    have hf_const : ∀ s : ℝ, HasDerivAt f 0 s := by
      intro s
      have hterm : ∀ k l : Fin m ⊕ Fin m,
          HasDerivAt (fun u => M u k i * symplecticForm m k l * M u l j)
            (((G * M s) k i) * symplecticForm m k l * M s l j +
             M s k i * symplecticForm m k l * ((G * M s) l j)) s := fun k l => by
        have h1 := ((hMd s k i).mul_const (symplecticForm m k l)).mul (hMd s l j)
        exact h1.congr_deriv (by ring)
      have hsum : HasDerivAt
          (fun u => ∑ l : Fin m ⊕ Fin m, ∑ k : Fin m ⊕ Fin m, M u k i * symplecticForm m k l * M u l j)
          (∑ l : Fin m ⊕ Fin m, ∑ k : Fin m ⊕ Fin m,
            (((G * M s) k i) * symplecticForm m k l * M s l j +
             M s k i * symplecticForm m k l * ((G * M s) l j))) s :=
        HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun k _ => hterm k l
      have hfeq : f = fun u => ∑ l : Fin m ⊕ Fin m, ∑ k : Fin m ⊕ Fin m,
          M u k i * symplecticForm m k l * M u l j := by
        ext u
        simp only [f, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [hfeq]
      refine hsum.congr_deriv ?_
      -- The derivative equals ((M s)ᵀ * (Gᵀ Ω + Ω G) * (M s)) i j = 0
      have hcalc : (∑ l : Fin m ⊕ Fin m, ∑ k : Fin m ⊕ Fin m,
            (((G * M s) k i) * symplecticForm m k l * M s l j +
             M s k i * symplecticForm m k l * ((G * M s) l j))) =
          ((M s).transpose * (G.transpose * symplecticForm m + symplecticForm m * G) * M s) i j := by
        have hA : (∑ l : Fin m ⊕ Fin m, ∑ k : Fin m ⊕ Fin m,
              ((G * M s) k i) * symplecticForm m k l * M s l j) =
            ((M s).transpose * (G.transpose * symplecticForm m) * M s) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
        have hB : (∑ l : Fin m ⊕ Fin m, ∑ k : Fin m ⊕ Fin m,
              M s k i * symplecticForm m k l * ((G * M s) l j)) =
            ((M s).transpose * (symplecticForm m * G) * M s) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          calc ∑ k, ∑ l, ∑ r, M s k i * symplecticForm m k l * (G l r * M s r j)
              = ∑ k, ∑ r, ∑ l, M s k i * (symplecticForm m k l * G l r) * M s r j := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
            _ = ∑ r, ∑ k, ∑ l, M s k i * (symplecticForm m k l * G l r) * M s r j :=
                Finset.sum_comm
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, ← hA, ← hB]
        simp only [Finset.sum_add_distrib]
      rw [hcalc, hG, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    have heq := is_const_of_deriv_eq_zero (fun s => (hf_const s).differentiableAt)
      (fun s => (hf_const s).deriv) t 0
    simpa [f, hM0] using heq
  refine ⟨?_, ?_, hlie, ?_, ?_, ?_⟩
  · intro m Δt ωMat hω
    unfold delayGenerator symplecticForm
    rw [Matrix.transpose_smul, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
      Matrix.transpose_zero, hω, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, ← smul_add]
    have h0 : Matrix.fromBlocks 0 (-ωMat) ωMat 0 * Matrix.fromBlocks 0 1 (-1) 0 +
        Matrix.fromBlocks 0 1 (-1) 0 * Matrix.fromBlocks 0 ωMat (-ωMat) 0 = 0 := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      simp [Matrix.fromBlocks_zero]
    rw [← Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_multiply, h0, smul_zero]
  · intro m RS IS RB IB hRS hIS hRB hIB
    unfold nonlinearGenerator symplecticForm
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero]
    congr 1 <;>
      simp only [Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_add, hRS, hIS, hRB,
        hIB, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_zero] <;>
      abel
  · intro m S B hS hB
    unfold nonlinearGenerator
    dsimp only
    rw [sub_eq_add_neg, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, Matrix.fromBlocks_add,
      Matrix.fromBlocks_smul]
    congr 1 <;>
      simp only [sub_zero, add_zero, Matrix.transpose_neg, Matrix.transpose_sub,
        Matrix.transpose_add, Matrix.transpose_zero, hS, hB, Matrix.zero_mul, Matrix.mul_zero,
        zero_add, neg_zero, smul_zero]
    · rw [two_smul]; noncomm_ring
    · rw [two_smul]; noncomm_ring
  · refine ⟨!![1, 0; 0, -1], !![0, 1; -1, 0], ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro h
      have h01 := congr_fun (congr_fun h 0) 1
      simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h01
      norm_num at h01
  · intro a b c
    have hT_symp : (truncatedSchurBlock a b c).transpose * symplecticForm 2 +
        symplecticForm 2 * truncatedSchurBlock a b c = 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [truncatedSchurBlock, symplecticForm, Matrix.fromBlocks_transpose,
          Matrix.fromBlocks_multiply]
    refine ⟨hT_symp, fun hb hc => ?_⟩
    have hbc : 0 < b * c := mul_pos hb hc
    have h0 : truncatedSchurExp a b c 0 = 1 := by
      unfold truncatedSchurExp
      simp only [mul_zero, zero_mul, Real.exp_zero, Real.cos_zero, Real.sin_zero, one_smul]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        (try fin_cases i) <;> (try fin_cases j) <;> simp
    have hode : ∀ α i j, HasDerivAt (fun s => truncatedSchurExp a b c s i j)
        ((truncatedSchurBlock a b c * truncatedSchurExp a b c α) i j) α := by
      intro α i j
      set r := √(b * c)
      set g := √(b / c)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hbc
      have hgpos : 0 < g := Real.sqrt_pos.mpr (div_pos hb hc)
      have hgr : g * r = b := by
        simp only [g, r]
        have : b / c * (b * c) = b * b := by field_simp [hc.ne']
        rw [← Real.sqrt_mul (div_pos hb hc).le, this, Real.sqrt_mul_self hb.le]
      have hgir : g⁻¹ * r = c := by
        simp only [g, r]
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (div_pos hb hc).le), inv_div]
        have : c / b * (b * c) = c * c := by field_simp [hb.ne']
        rw [this, Real.sqrt_mul_self hc.le]
      have hea : HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * α) * a) α := by
        simpa using ((hasDerivAt_id α).const_mul a).exp
      have hena : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * α) * (-a)) α := by
        simpa using ((hasDerivAt_id α).const_mul (-a)).exp
      have hcd : HasDerivAt (fun s => Real.cos (s * r)) (-Real.sin (α * r) * r) α := by
        simpa using ((hasDerivAt_id α).mul_const r).cos
      have hsd : HasDerivAt (fun s => Real.sin (s * r)) (Real.cos (α * r) * r) α := by
        simpa using ((hasDerivAt_id α).mul_const r).sin
      unfold truncatedSchurBlock truncatedSchurExp
      rw [Matrix.fromBlocks_multiply]
      rcases i with i | i <;> rcases j with j | j
      · fin_cases i <;> fin_cases j <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.mul_apply,
            Matrix.zero_mul, Matrix.mul_zero, Fin.sum_univ_two, Fin.isValue, Fin.mk_zero,
            Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, smul_eq_mul, add_zero]
        · exact (hea.mul hcd).congr_deriv (by
            have hbg : b * g⁻¹ = r := by rw [← hgr]; field_simp [hgpos.ne']
            calc Real.exp (a * α) * a * Real.cos (α * r) + Real.exp (a * α) * (-Real.sin (α * r) * r)
                = Real.exp (a * α) * a * Real.cos (α * r) -
                    Real.exp (a * α) * Real.sin (α * r) * (b * g⁻¹) := by rw [hbg]; ring
              _ = _ := by ring)
        · exact (hea.mul (hsd.const_mul (-g))).congr_deriv (by
            calc Real.exp (a * α) * a * (-g * Real.sin (α * r)) +
                  Real.exp (a * α) * (-g * (Real.cos (α * r) * r))
                = Real.exp (a * α) * a * (-g * Real.sin (α * r)) -
                    Real.exp (a * α) * Real.cos (α * r) * (g * r) := by ring
              _ = Real.exp (a * α) * a * (-g * Real.sin (α * r)) -
                    Real.exp (a * α) * Real.cos (α * r) * b := by rw [hgr]
              _ = _ := by ring)
        · exact (hea.mul (hsd.const_mul g⁻¹)).congr_deriv (by
            calc Real.exp (a * α) * a * (g⁻¹ * Real.sin (α * r)) +
                  Real.exp (a * α) * (g⁻¹ * (Real.cos (α * r) * r))
                = Real.exp (a * α) * a * (g⁻¹ * Real.sin (α * r)) +
                    Real.exp (a * α) * Real.cos (α * r) * (g⁻¹ * r) := by ring
              _ = Real.exp (a * α) * a * (g⁻¹ * Real.sin (α * r)) +
                    Real.exp (a * α) * Real.cos (α * r) * c := by rw [hgir]
              _ = _ := by ring)
        · exact (hea.mul hcd).congr_deriv (by
            have hcg : c * g = r := by rw [← hgir]; field_simp [hgpos.ne']
            calc Real.exp (a * α) * a * Real.cos (α * r) + Real.exp (a * α) * (-Real.sin (α * r) * r)
                = Real.exp (a * α) * a * Real.cos (α * r) -
                    Real.exp (a * α) * Real.sin (α * r) * (c * g) := by rw [hcg]; ring
              _ = _ := by ring)
      · simp [Matrix.fromBlocks_apply₁₂]; exact hasDerivAt_const α 0
      · simp [Matrix.fromBlocks_apply₂₁]; exact hasDerivAt_const α 0
      · fin_cases i <;> fin_cases j <;>
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.mul_apply,
            Matrix.zero_mul, Matrix.mul_zero, Fin.sum_univ_two, Fin.isValue, Fin.mk_zero,
            Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, smul_eq_mul, zero_add]
        · exact (hena.mul hcd).congr_deriv (by
            have hcg : c * g = r := by rw [← hgir]; field_simp [hgpos.ne']
            calc Real.exp (-a * α) * -a * Real.cos (α * r) + Real.exp (-a * α) * (-Real.sin (α * r) * r)
                = Real.exp (-a * α) * -a * Real.cos (α * r) -
                    Real.exp (-a * α) * Real.sin (α * r) * (c * g) := by rw [hcg]; ring
              _ = _ := by ring)
        · exact (hena.mul (hsd.const_mul (-g⁻¹))).congr_deriv (by
            calc Real.exp (-a * α) * -a * (-g⁻¹ * Real.sin (α * r)) +
                  Real.exp (-a * α) * (-g⁻¹ * (Real.cos (α * r) * r))
                = Real.exp (-a * α) * -a * (-g⁻¹ * Real.sin (α * r)) -
                    Real.exp (-a * α) * Real.cos (α * r) * (g⁻¹ * r) := by ring
              _ = Real.exp (-a * α) * -a * (-g⁻¹ * Real.sin (α * r)) -
                    Real.exp (-a * α) * Real.cos (α * r) * c := by rw [hgir]
              _ = _ := by ring)
        · exact (hena.mul (hsd.const_mul g)).congr_deriv (by
            calc Real.exp (-a * α) * -a * (g * Real.sin (α * r)) +
                  Real.exp (-a * α) * (g * (Real.cos (α * r) * r))
                = Real.exp (-a * α) * -a * (g * Real.sin (α * r)) +
                    Real.exp (-a * α) * Real.cos (α * r) * (g * r) := by ring
              _ = Real.exp (-a * α) * -a * (g * Real.sin (α * r)) +
                    Real.exp (-a * α) * Real.cos (α * r) * b := by rw [hgr]
              _ = _ := by ring)
        · exact (hena.mul hcd).congr_deriv (by
            have hbg : b * g⁻¹ = r := by rw [← hgr]; field_simp [hgpos.ne']
            calc Real.exp (-a * α) * -a * Real.cos (α * r) + Real.exp (-a * α) * (-Real.sin (α * r) * r)
                = Real.exp (-a * α) * -a * Real.cos (α * r) -
                    Real.exp (-a * α) * Real.sin (α * r) * (b * g⁻¹) := by rw [hbg]; ring
              _ = _ := by ring)
    exact ⟨h0, hode, hlie (truncatedSchurBlock a b c) (truncatedSchurExp a b c) hT_symp h0 hode⟩

/-! ### Section 3: Squeezed vs Thermal Time-Local Degeneracy & Gaussian Measures (`c003`) -/

/-- Bosonic Gaussian von Neumann entropy function
$s(x) = \frac{x+1}{2}\log_2\frac{x+1}{2} - \frac{x-1}{2}\log_2\frac{x-1}{2}$
for symplectic eigenvalue $x \ge 1$ (Methods Eq. (26), with $0 \log 0 = 0$ at $x = 1$). -/
public noncomputable def bosonicEntropyTerm (x : ℝ) : ℝ :=
  if x ≤ 1 then 0
  else ((x + 1) / 2) * (Real.log ((x + 1) / 2) / Real.log 2) -
    ((x - 1) / 2) * (Real.log ((x - 1) / 2) / Real.log 2)

/-- Gaussian logarithmic negativity $L(\tilde{\nu}_1, \tilde{\nu}_2) =
\max(0, -\log_2(\min(\tilde{\nu}_1, \tilde{\nu}_2)))$ from Methods Eq. (27). -/
public noncomputable def gaussianLogNeg (ν₁ ν₂ : ℝ) : ℝ :=
  max 0 (-(Real.log (min ν₁ ν₂) / Real.log 2))

/-- **Claim `c003` (Time-Local Squeezed Extraction vs Thermal Phase Degeneracy, and
Gaussian Entropy / Logarithmic Negativity, Eqs. (26)–(27), (124)–(131))**:
1. **Single-mode squeezed state time-local extraction (Eqs. (124)–(127))**:
   With unit-norm $\zeta_{\mathrm{LO}}$ and phase-rotated quadrature overlaps satisfying
   $(\zeta_{\mathrm{LO}}(\Delta t, \pi/2)^\mathsf{T}\tilde{\zeta}_x)^2 =
   (\zeta_{\mathrm{LO}}(\Delta t, 0)^\mathsf{T}\tilde{\zeta}_p)^2$ and
   $(\zeta_{\mathrm{LO}}(\Delta t, \pi/2)^\mathsf{T}\tilde{\zeta}_p)^2 =
   (\zeta_{\mathrm{LO}}(\Delta t, 0)^\mathsf{T}\tilde{\zeta}_x)^2$:
   - At $\Delta t = 0$ with $\zeta_{\mathrm{LO}}(0, 0)^\mathsf{T}\tilde{\zeta}_p = 0$, the squeezing
     ratio $r = \frac{g(0,0,0,0) - 1/2}{g(0,0,\pi/2,\pi/2) - 1/2} = \frac{\sigma_x - 1/2}{\sigma_p - 1/2}$
     is independent of the overlap magnitude (Eq. (125));
   - For arbitrary $\Delta t$, $(g(\Delta t,\Delta t,0,0) - 1/2) - r(g(\Delta t,\Delta t,\pi/2,\pi/2) - 1/2) =
     (1 - r^2)(\sigma_p - 1/2)(\zeta_{\mathrm{LO}}(\Delta t, 0)^\mathsf{T}\tilde{\zeta}_p)^2$ (Eq. (126)).
2. **Thermal / isotropic phase-invariance degeneracy vs two-time sensitivity (Eqs. (128), (130)–(131))**:
   When $\sigma_x = \sigma_p = \sigma$ (e.g., thermal state $\sigma = n_{\mathrm{th}} + 1/2$),
   rotating the local oscillator by any phase $\phi$ leaves the time-local signal
   $g(\Delta t, \Delta t, \phi, \phi)$ strictly invariant (erasing all carrier phase information),
   whereas the two-time cross-correlation $g(\Delta t_a, \Delta t_b, \phi_a, \phi_b)$ retains
   explicit dependence on $\cos(\phi_a - \phi_b)$ and $\sin(\phi_a - \phi_b)$.
3. **Bosonic entropy & logarithmic negativity (Eqs. (26)–(27))**:
   $s(1) = 0$, $s(x) > 0$ for all $x > 1$ (with $s'(x) = \frac{1}{2\ln 2}\ln\frac{x+1}{x-1} > 0$),
   and for $\tilde{\nu}_1, \tilde{\nu}_2 > 0$, $L(\tilde{\nu}_1, \tilde{\nu}_2) \ge 0$ with
   $L(\tilde{\nu}_1, \tilde{\nu}_2) > 0 \iff \min(\tilde{\nu}_1, \tilde{\nu}_2) < 1$. -/
public theorem time_local_squeezed_vs_thermal_degeneracy_and_gaussian_measures_eq26_eq27_eq124_eq131 :
    (∀ σx σp ux up u0 : ℝ, σp ≠ 1 / 2 → u0 ≠ 0 →
      let g0_0 := (σx - 1 / 2) * u0 ^ 2 + (σp - 1 / 2) * 0 ^ 2 + 1 / 2
      let g0_p := (σx - 1 / 2) * 0 ^ 2 + (σp - 1 / 2) * u0 ^ 2 + 1 / 2
      let r := (g0_0 - 1 / 2) / (g0_p - 1 / 2)
      let g_0 := (σx - 1 / 2) * ux ^ 2 + (σp - 1 / 2) * up ^ 2 + 1 / 2
      let g_p := (σx - 1 / 2) * up ^ 2 + (σp - 1 / 2) * ux ^ 2 + 1 / 2
      r = (σx - 1 / 2) / (σp - 1 / 2) ∧
      (g_0 - 1 / 2) - r * (g_p - 1 / 2) = (1 - r ^ 2) * (σp - 1 / 2) * up ^ 2) ∧
    (∀ nth ax ap bx bp φa φb : ℝ,
      let ux := fun a p φ => a * Real.cos φ - p * Real.sin φ
      let up := fun a p φ => a * Real.sin φ + p * Real.cos φ
      nth * (ux ax ap φa ^ 2 + up ax ap φa ^ 2) + 1 / 2 =
        nth * (ax ^ 2 + ap ^ 2) + 1 / 2 ∧
      nth * (ux ax ap φa * ux bx bp φb + up ax ap φa * up bx bp φb) =
        nth * ((ax * bx + ap * bp) * Real.cos (φa - φb) +
               (ax * bp - ap * bx) * Real.sin (φa - φb))) ∧
    (bosonicEntropyTerm 1 = 0 ∧
      (∀ x : ℝ, 1 < x → 0 < bosonicEntropyTerm x ∧
        HasDerivAt bosonicEntropyTerm (Real.log ((x + 1) / (x - 1)) / (2 * Real.log 2)) x) ∧
      (∀ ν₁ ν₂ : ℝ, 0 < ν₁ → 0 < ν₂ →
        0 ≤ gaussianLogNeg ν₁ ν₂ ∧
        (0 < gaussianLogNeg ν₁ ν₂ ↔ min ν₁ ν₂ < 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σx σp ux up u0 hσp hu0
    have hdp : σp - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσp
    have hu02 : u0 ^ 2 ≠ 0 := pow_ne_zero 2 hu0
    set a := σx - 1 / 2
    set b := σp - 1 / 2
    have hb : b ≠ 0 := hdp
    have hr : (a * u0 ^ 2 + b * 0 ^ 2 + 1 / 2 - 1 / 2) /
        (a * 0 ^ 2 + b * u0 ^ 2 + 1 / 2 - 1 / 2) = a / b := by
      have h1 : a * u0 ^ 2 + b * 0 ^ 2 + 1 / 2 - 1 / 2 = a * u0 ^ 2 := by ring
      have h2 : a * 0 ^ 2 + b * u0 ^ 2 + 1 / 2 - 1 / 2 = b * u0 ^ 2 := by ring
      rw [h1, h2, mul_div_mul_right a b hu02]
    refine ⟨hr, ?_⟩
    rw [hr]
    field_simp [hb]; ring
  · intro nth ax ap bx bp φa φb
    constructor
    · have hcs := Real.cos_sq_add_sin_sq φa
      have : (ax * Real.cos φa - ap * Real.sin φa) ^ 2 +
          (ax * Real.sin φa + ap * Real.cos φa) ^ 2 =
          (ax ^ 2 + ap ^ 2) * (Real.cos φa ^ 2 + Real.sin φa ^ 2) := by ring
      rw [this, hcs, mul_one]
    · rw [Real.cos_sub, Real.sin_sub]; ring
  · refine ⟨by unfold bosonicEntropyTerm; simp, ?_, ?_⟩
    · intro x hx
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hxp : 0 < (x + 1) / 2 := by linarith
      have hxm : 0 < (x - 1) / 2 := by linarith
      -- First prove derivative on (1, ∞)
      have hderiv : ∀ y : ℝ, 1 < y →
          HasDerivAt bosonicEntropyTerm (Real.log ((y + 1) / (y - 1)) / (2 * Real.log 2)) y := by
        intro y hy
        have hloc : bosonicEntropyTerm =ᶠ[nhds y] fun z =>
            ((z + 1) / 2) * (Real.log ((z + 1) / 2) / Real.log 2) -
              ((z - 1) / 2) * (Real.log ((z - 1) / 2) / Real.log 2) := by
          filter_upwards [Ioi_mem_nhds hy] with z hz
          unfold bosonicEntropyTerm
          simp [not_le.mpr hz]
        have h1 : HasDerivAt (fun z : ℝ => (z + 1) / 2) (1 / 2) y := by
          simpa using ((hasDerivAt_id y).add_const 1).div_const 2
        have h2 : HasDerivAt (fun z : ℝ => (z - 1) / 2) (1 / 2) y := by
          simpa using ((hasDerivAt_id y).sub_const 1).div_const 2
        have hyp : (y + 1) / 2 ≠ 0 := by linarith
        have hym : (y - 1) / 2 ≠ 0 := by linarith
        have hlogp : HasDerivAt (fun z : ℝ => Real.log ((z + 1) / 2) / Real.log 2)
            ((1 / 2) / ((y + 1) / 2) / Real.log 2) y := (h1.log hyp).div_const (Real.log 2)
        have hlogm : HasDerivAt (fun z : ℝ => Real.log ((z - 1) / 2) / Real.log 2)
            ((1 / 2) / ((y - 1) / 2) / Real.log 2) y := (h2.log hym).div_const (Real.log 2)
        have hd := (h1.mul hlogp).sub (h2.mul hlogm)
        refine (hd.congr_of_eventuallyEq hloc).congr_deriv ?_
        have hlog_sub : Real.log ((y + 1) / 2) - Real.log ((y - 1) / 2) =
            Real.log ((y + 1) / (y - 1)) := by
          rw [← Real.log_div hyp hym]
          congr 1; field_simp [show y - 1 ≠ 0 by linarith]
        have hcalc : 1 / 2 * (Real.log ((y + 1) / 2) / Real.log 2) +
            (y + 1) / 2 * (1 / 2 / ((y + 1) / 2) / Real.log 2) -
            (1 / 2 * (Real.log ((y - 1) / 2) / Real.log 2) +
              (y - 1) / 2 * (1 / 2 / ((y - 1) / 2) / Real.log 2)) =
            (Real.log ((y + 1) / 2) - Real.log ((y - 1) / 2)) / (2 * Real.log 2) := by
          field_simp [hyp, hym, hlog2.ne']; ring
        rw [hcalc, hlog_sub]
      -- Positivity for x > 1: show directly via (x+1)/2 * log((x+1)/2) > (x-1)/2 * log((x-1)/2)
      -- Since (x+1)/2 > 1, log((x+1)/2) > 0, and if (x-1)/2 ≤ 1 then (x-1)/2 * log((x-1)/2) ≤ 0!
      -- If (x-1)/2 > 1, then both terms are positive and (x+1)/2 > (x-1)/2 > 1 gives strict inequality!
      have hpos : 0 < bosonicEntropyTerm x := by
        unfold bosonicEntropyTerm
        simp only [not_le.mpr hx, ite_false]
        have hgt1 : 1 < (x + 1) / 2 := by linarith
        have hlp : 0 < Real.log ((x + 1) / 2) := Real.log_pos hgt1
        by_cases hm : (x - 1) / 2 ≤ 1
        · have hlm : Real.log ((x - 1) / 2) ≤ 0 := Real.log_nonpos hxm.le hm
          have ht1 : 0 < (x + 1) / 2 * (Real.log ((x + 1) / 2) / Real.log 2) := by positivity
          have ht2 : (x - 1) / 2 * (Real.log ((x - 1) / 2) / Real.log 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hxm.le (div_nonpos_of_nonpos_of_nonneg hlm hlog2.le)
          linarith
        · have hmlt : 1 < (x - 1) / 2 := not_le.mp hm
          have hlm : 0 < Real.log ((x - 1) / 2) := Real.log_pos hmlt
          have hlog_lt : Real.log ((x - 1) / 2) < Real.log ((x + 1) / 2) :=
            Real.log_lt_log hxm (by linarith)
          have hdiv_lt : Real.log ((x - 1) / 2) / Real.log 2 < Real.log ((x + 1) / 2) / Real.log 2 :=
            div_lt_div_of_pos_right hlog_lt hlog2
          have hmul_lt : (x - 1) / 2 * (Real.log ((x - 1) / 2) / Real.log 2) <
              (x + 1) / 2 * (Real.log ((x + 1) / 2) / Real.log 2) :=
            mul_lt_mul' (by linarith) hdiv_lt (by positivity) hxp
          linarith
      exact ⟨hpos, hderiv x hx⟩
    · intro ν₁ ν₂ h1 h2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmin : 0 < min ν₁ ν₂ := lt_min h1 h2
      unfold gaussianLogNeg
      refine ⟨le_max_left _ _, ?_⟩
      simp only [lt_max_iff, lt_self_iff_false, false_or, neg_pos]
      rw [div_neg_iff]
      constructor
      · intro h
        rcases h with ⟨_, hneg⟩ | ⟨hneg, _⟩
        · linarith
        · exact (Real.log_neg_iff hmin).mp hneg
      · intro h
        exact Or.inr ⟨Real.log_neg hmin h, hlog2⟩

/-! ### Section 4: Fock Schur Complement, Exact Laguerre–Gaussian Integral & Repaired Husimi Mixture (`c004`) -/

/-- Rising factorial (Pochhammer symbol) $(a)_m = \prod_{j=0}^{m-1} (a + j)$. -/
public def risingFac (a : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (a + (j : ℝ))

/-- Generalized Laguerre polynomial
$L_n^{(\alpha)}(x) = \sum_{k=0}^n \frac{(\alpha + k + 1)_{n - k}}{(n - k)!} \frac{(-x)^k}{k!}$. -/
public noncomputable def genLaguerre (n : ℕ) (α x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (risingFac (α + (k : ℝ) + 1) (n - k) / ((n - k).factorial : ℝ)) *
      ((-x) ^ k / (k.factorial : ℝ))

/-- Single-mode $n$-photon Fock Husimi $Q$-function
$Q_n(x, p) = \left(\frac{x^2 + p^2}{2}\right)^n \frac{1}{\pi n!} \exp\!\left(-\frac{x^2 + p^2}{4}\right)$
from Supplementary Eq. (161). -/
public noncomputable def fockHusimiQ (n : ℕ) (x p : ℝ) : ℝ :=
  (((x ^ 2 + p ^ 2) / 2) ^ n) * (1 / (Real.pi * (n.factorial : ℝ))) *
    Real.exp (-(x ^ 2 + p ^ 2) / 4)

private lemma risingFac_zero (a : ℝ) : risingFac a 0 = 1 := by
  simp [risingFac]

private lemma risingFac_succ (a : ℝ) (m : ℕ) :
    risingFac a (m + 1) = risingFac a m * (a + (m : ℝ)) := by
  simp [risingFac, Finset.prod_range_succ]

private lemma risingFac_add (a : ℝ) (m n : ℕ) :
    risingFac a (m + n) = risingFac a m * risingFac (a + (m : ℝ)) n := by
  induction n with
  | zero => simp [risingFac_zero]
  | succ k ih =>
    rw [← add_assoc, risingFac_succ, ih, risingFac_succ, mul_assoc]
    congr 2; push_cast; ring

private lemma risingFac_one (m : ℕ) : risingFac 1 m = (m.factorial : ℝ) := by
  induction m with
  | zero => simp [risingFac_zero]
  | succ k ih =>
    rw [risingFac_succ, ih, Nat.factorial_succ]
    push_cast; ring

private lemma risingFac_half (m : ℕ) :
    risingFac (1 / 2) m = ((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
  induction m with
  | zero => simp [risingFac_zero]
  | succ k ih =>
    rw [risingFac_succ, ih]
    have hfac2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hfac2, Nat.factorial_succ]
    have h4 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by ring
    rw [h4]
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hfk, h4k, hk1]
    ring

private lemma risingFac_half_shift (k m : ℕ) :
    risingFac ((k : ℝ) + 1 / 2) m / ((m.factorial : ℝ) * (k.factorial : ℝ)) =
      (((2 * (k + m)).factorial : ℝ) / ((4 : ℝ) ^ (k + m) * ((k + m).factorial : ℝ))) *
        ((4 : ℝ) ^ k / ((m.factorial : ℝ) * ((2 * k).factorial : ℝ))) := by
  have hprod : risingFac (1 / 2) k * risingFac ((k : ℝ) + 1 / 2) m = risingFac (1 / 2) (k + m) := by
    rw [risingFac_add]; congr 2; ring
  have h1 : risingFac (1 / 2) k = ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ)) :=
    risingFac_half k
  have h2 : risingFac (1 / 2) (k + m) =
      ((2 * (k + m)).factorial : ℝ) / ((4 : ℝ) ^ (k + m) * ((k + m).factorial : ℝ)) :=
    risingFac_half (k + m)
  have hne1 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : ((k + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  have h4km : (4 : ℝ) ^ (k + m) ≠ 0 := by positivity
  have hsol : risingFac ((k : ℝ) + 1 / 2) m =
      risingFac (1 / 2) (k + m) / risingFac (1 / 2) k := by
    have hrk : risingFac (1 / 2) k ≠ 0 := by rw [h1]; positivity
    rw [eq_div_iff hrk, mul_comm]; exact hprod
  rw [hsol, h1, h2]
  field_simp [hne1, hne2, hne3, hne4, h4k, h4km]

private lemma genLaguerre_neg_half_eq (n : ℕ) (x : ℝ) :
    genLaguerre n (-1 / 2) x =
      (((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ))) *
        ∑ k ∈ Finset.range (n + 1),
          ((4 : ℝ) ^ k / (((n - k).factorial : ℝ) * ((2 * k).factorial : ℝ))) * (-x) ^ k := by
  unfold genLaguerre
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have harg : -1 / 2 + (k : ℝ) + 1 = (k : ℝ) + 1 / 2 := by ring
  rw [harg]
  have hshift := risingFac_half_shift k (n - k)
  rw [Nat.add_sub_cancel' hkn] at hshift
  calc risingFac ((k : ℝ) + 1 / 2) (n - k) / ((n - k).factorial : ℝ) * ((-x) ^ k / (k.factorial : ℝ))
      = (risingFac ((k : ℝ) + 1 / 2) (n - k) / (((n - k).factorial : ℝ) * (k.factorial : ℝ))) *
          (-x) ^ k := by ring
    _ = (((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ))) *
          ((4 : ℝ) ^ k / (((n - k).factorial : ℝ) * ((2 * k).factorial : ℝ)) * (-x) ^ k) := by
          rw [hshift]; ring

private lemma genLaguerre_zero_eq (n : ℕ) (x : ℝ) :
    genLaguerre n 0 x =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * ((-x) ^ k / (k.factorial : ℝ))) := by
  unfold genLaguerre
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have harg : (0 : ℝ) + (k : ℝ) + 1 = 1 + (k : ℝ) := by ring
  rw [harg]
  have hrf : risingFac (1 + (k : ℝ)) (n - k) = (n.factorial : ℝ) / (k.factorial : ℝ) := by
    have hadd := risingFac_add 1 k (n - k)
    rw [Nat.add_sub_cancel' hkn, risingFac_one, risingFac_one] at hadd
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk0]; linarith
  rw [hrf]
  have hch : (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial hkn
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hmulr : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hmul
    field_simp [hfk, hfnk]; linarith
  rw [hch]; ring

-- Chu-Vandermonde for rising factorials: ∑_{i=0}^N (a)_i / i! * (b)_{N-i} / (N-i)! = (a + b)_N / N!
private lemma risingFac_chu_vandermonde (a b : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1),
      (risingFac a i / (i.factorial : ℝ)) * (risingFac b (N - i) / ((N - i).factorial : ℝ)) =
      risingFac (a + b) N / (N.factorial : ℝ) := by
  induction N generalizing a b with
  | zero => simp [risingFac_zero]
  | succ n ih =>
    -- Prove by multiplying by (n + 1) and splitting (a + b + n) = (a + i) + (b + (n - i))!
    have hN1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    suffices h : ((n + 1 : ℕ) : ℝ) *
        ∑ i ∈ Finset.range (n + 2),
          (risingFac a i / (i.factorial : ℝ)) * (risingFac b (n + 1 - i) / ((n + 1 - i).factorial : ℝ)) =
        risingFac (a + b) (n + 1) / (n.factorial : ℝ) by
      rw [hfac, mul_comm ((n + 1 : ℕ) : ℝ), ← div_div, eq_div_iff hN1]
      linarith
    have hsplit : ((n + 1 : ℕ) : ℝ) *
        ∑ i ∈ Finset.range (n + 2),
          (risingFac a i / (i.factorial : ℝ)) * (risingFac b (n + 1 - i) / ((n + 1 - i).factorial : ℝ)) =
        ∑ i ∈ Finset.range (n + 2),
          ((i : ℝ) * (risingFac a i / (i.factorial : ℝ)) *
              (risingFac b (n + 1 - i) / ((n + 1 - i).factorial : ℝ)) +
           (risingFac a i / (i.factorial : ℝ)) *
              (((n + 1 - i : ℕ) : ℝ) * (risingFac b (n + 1 - i) / ((n + 1 - i).factorial : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsum_i : (i : ℝ) + ((n + 1 - i : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hi_le
      calc ((n + 1 : ℕ) : ℝ) *
            ((risingFac a i / (i.factorial : ℝ)) * (risingFac b (n + 1 - i) / ((n + 1 - i).factorial : ℝ)))
          = ((i : ℝ) + ((n + 1 - i : ℕ) : ℝ)) *
            ((risingFac a i / (i.factorial : ℝ)) * (risingFac b (n + 1 - i) / ((n + 1 - i).factorial : ℝ))) := by
              rw [hsum_i]
        _ = _ := by ring
    rw [hsplit, Finset.sum_add_distrib]
    -- First sum: i = 0 vanishes; shift j = i - 1 ∈ range (n + 1)
    have hsum1 : ∑ i ∈ Finset.range (n + 2),
        (i : ℝ) * (risingFac a i / (i.factorial : ℝ)) *
          (risingFac b (n + 1 - i) / ((n + 1 - i).factorial : ℝ)) =
        a * (risingFac (a + 1 + b) n / (n.factorial : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          ((j + 1 : ℕ) : ℝ) * (risingFac a (j + 1) / ((j + 1).factorial : ℝ)) *
            (risingFac b (n + 1 - (j + 1)) / ((n + 1 - (j + 1)).factorial : ℝ)) =
          a * ((risingFac (a + 1) j / (j.factorial : ℝ)) *
            (risingFac b (n - j) / ((n - j).factorial : ℝ))) := by
        intro j _
        have hrf_a : risingFac a (j + 1) = a * risingFac (a + 1) j := by
          have := risingFac_add a 1 j
          rw [show 1 + j = j + 1 by omega, show risingFac a 1 = a by simp [risingFac]] at this
          simpa using this
        have hfj : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hsub : n + 1 - (j + 1) = n - j := by omega
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hrf_a, hfj, hsub]
        field_simp [hj1]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih (a + 1) b]
    -- Second sum: i = n + 1 vanishes; remaining i ∈ range (n + 1)
    have hsum2 : ∑ i ∈ Finset.range (n + 2),
        (risingFac a i / (i.factorial : ℝ)) *
          (((n + 1 - i : ℕ) : ℝ) * (risingFac b (n + 1 - i) / ((n + 1 - i).factorial : ℝ))) =
        b * (risingFac (a + (b + 1)) n / (n.factorial : ℝ)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          (risingFac a i / (i.factorial : ℝ)) *
            (((n + 1 - i : ℕ) : ℝ) * (risingFac b (n + 1 - i) / ((n + 1 - i).factorial : ℝ))) =
          b * ((risingFac a i / (i.factorial : ℝ)) *
            (risingFac (b + 1) (n - i) / ((n - i).factorial : ℝ))) := by
        intro i hi
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : n + 1 - i = (n - i) + 1 := by omega
        rw [hsub]
        have hrf_b : risingFac b ((n - i) + 1) = b * risingFac (b + 1) (n - i) := by
          have := risingFac_add b 1 (n - i)
          rw [show 1 + (n - i) = (n - i) + 1 by omega, show risingFac b 1 = b by simp [risingFac]] at this
          simpa using this
        have hfni : (((n - i) + 1).factorial : ℝ) = (((n - i) + 1 : ℕ) : ℝ) * ((n - i).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hne : (((n - i) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hrf_b, hfni]
        field_simp [hne]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih a (b + 1)]
    rw [hsum1, hsum2, show a + 1 + b = a + b + 1 by ring, show a + (b + 1) = a + b + 1 by ring]
    have hrf_ab : risingFac (a + b) (n + 1) = (a + b) * risingFac (a + b + 1) n := by
      have := risingFac_add (a + b) 1 n
      rw [show 1 + n = n + 1 by omega, show risingFac (a + b) 1 = a + b by simp [risingFac]] at this
      simpa using this
    rw [hrf_ab]; ring

/-- Laguerre addition theorem: $L_n^{(\alpha + \beta + 1)}(x + y) = \sum_{i=0}^n L_i^{(\alpha)}(x) L_{n-i}^{(\beta)}(y)$. -/
private lemma genLaguerre_add_theorem (n : ℕ) (α β x y : ℝ) :
    ∑ i ∈ Finset.range (n + 1), genLaguerre i α x * genLaguerre (n - i) β y =
      genLaguerre n (α + β + 1) (x + y) := by
  -- Expand LHS into a triple sum over (i, j, k) with j ≤ i, k ≤ n - i, reindex by m = j + k and r = i - j!
  unfold genLaguerre
  -- Rewrite LHS as sum over (i, j, k) with i ≤ n, j ≤ i, k ≤ n - i
  have hLHS : ∑ i ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (i + 1),
          risingFac (α + ↑j + 1) (i - j) / ↑(i - j).factorial * ((-x) ^ j / ↑j.factorial)) *
        (∑ k ∈ Finset.range (n - i + 1),
          risingFac (β + ↑k + 1) (n - i - k) / ↑(n - i - k).factorial * ((-y) ^ k / ↑k.factorial)) =
      ∑ m ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (m + 1),
          ((-x) ^ j / ↑j.factorial) * ((-y) ^ (m - j) / ↑(m - j).factorial) *
            ∑ r ∈ Finset.range (n - m + 1),
              (risingFac (α + ↑j + 1) r / ↑r.factorial) *
              (risingFac (β + ↑(m - j) + 1) (n - m - r) / ↑(n - m - r).factorial) := by
    -- Bijection between {(i, k, j) : i ≤ n, k ≤ n - i, j ≤ i} and {(m, j, r) : m ≤ n, j ≤ m, r ≤ n - m}
    -- via m = j + k, r = i - j (inverse: i = j + r, k = m - j).
    have htriple : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (u : ℕ → ℕ → Finset ℕ)
        (f : ℕ → ℕ → ℕ → ℝ),
        ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, f a b c =
          ∑ p ∈ (s.sigma t).sigma (fun q => u q.1 q.2), f p.1.1 p.1.2 p.2 := fun s t u f => by
      rw [Finset.sum_sigma', Finset.sum_sigma']
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [htriple, htriple]
    refine Finset.sum_bij
      (fun p _ => ⟨⟨p.2 + p.1.2, p.2⟩, p.1.1 - p.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, k⟩, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨⟨i₁, k₁⟩, j₁⟩ hp₁ ⟨⟨i₂, k₂⟩, j₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      rcases Sigma.mk.inj_iff.mp heq with ⟨hq, hir⟩
      rcases Sigma.mk.inj_iff.mp hq with ⟨hjk, hj⟩
      simp only [heq_eq_eq] at hjk hj hir
      change j₁ + k₁ = j₂ + k₂ at hjk
      change j₁ = j₂ at hj
      change i₁ - j₁ = i₂ - j₂ at hir
      have hi : i₁ = i₂ := by omega
      have hk : k₁ = k₂ := by omega
      subst hi; subst hj; subst hk; rfl
    · rintro ⟨⟨m, j⟩, r⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨⟨j + r, m - j⟩, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · refine Sigma.ext (Sigma.ext ?_ ?_) ?_
        · dsimp only; omega
        · simp only [heq_eq_eq]
        · simp only [heq_eq_eq]; omega
    · rintro ⟨⟨i, k⟩, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have h1 : j + k - j = k := by omega
      have h2 : n - (j + k) - (i - j) = n - i - k := by omega
      rw [h1, h2]; ring
  rw [hLHS]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hinner : ∀ j ∈ Finset.range (m + 1),
      ∑ r ∈ Finset.range (n - m + 1),
        (risingFac (α + ↑j + 1) r / ↑r.factorial) *
        (risingFac (β + ↑(m - j) + 1) (n - m - r) / ↑(n - m - r).factorial) =
      risingFac (α + β + 1 + ↑m + 1) (n - m) / ↑(n - m).factorial := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [risingFac_chu_vandermonde]
    congr 2
    have hj_add : (j : ℝ) + ((m - j : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.add_sub_of_le hjm
    linarith
  have hsum_j : ∑ j ∈ Finset.range (m + 1),
      ((-x) ^ j / ↑j.factorial) * ((-y) ^ (m - j) / ↑(m - j).factorial) =
      (-(x + y)) ^ m / ↑m.factorial := by
    have hpow := add_pow (-x) (-y) m
    rw [show -x + -y = -(x + y) by ring] at hpow
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hpow, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch := Nat.choose_mul_factorial_mul_factorial hjm
    have hchr : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast hch
    have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfmj : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
    field_simp [hfm, hfj, hfmj]
    calc (-x) ^ j * (-y) ^ (m - j) * (m.factorial : ℝ)
        = (-x) ^ j * (-y) ^ (m - j) * ((m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ)) := by
            rw [hchr]
      _ = _ := by ring
  calc ∑ j ∈ Finset.range (m + 1),
        ((-x) ^ j / ↑j.factorial) * ((-y) ^ (m - j) / ↑(m - j).factorial) *
          ∑ r ∈ Finset.range (n - m + 1),
            (risingFac (α + ↑j + 1) r / ↑r.factorial) *
            (risingFac (β + ↑(m - j) + 1) (n - m - r) / ↑(n - m - r).factorial)
      = ∑ j ∈ Finset.range (m + 1),
          ((-x) ^ j / ↑j.factorial) * ((-y) ^ (m - j) / ↑(m - j).factorial) *
            (risingFac (α + β + 1 + ↑m + 1) (n - m) / ↑(n - m).factorial) :=
        Finset.sum_congr rfl fun j hj => by rw [hinner j hj]
    _ = (∑ j ∈ Finset.range (m + 1),
          ((-x) ^ j / ↑j.factorial) * ((-y) ^ (m - j) / ↑(m - j).factorial)) *
          (risingFac (α + β + 1 + ↑m + 1) (n - m) / ↑(n - m).factorial) := by
        rw [← Finset.sum_mul]
    _ = (risingFac (α + β + 1 + ↑m + 1) (n - m) / ↑(n - m).factorial) *
          ((-(x + y)) ^ m / ↑m.factorial) := by rw [hsum_j]; ring

-- Even Gaussian moments: ∫ y^(2r) * exp(-a y^2) dy = (2r)! / (4^r r! a^r) * √(π/a) for a > 0
private lemma integrable_pow_mul_gaussian (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => y ^ k * Real.exp (-a * y ^ 2)) := by
  -- Use polynomial growth vs exp(-a/2 * y^2): |y|^k * exp(-a/2 * y^2) is bounded!
  have hg : Integrable (fun y : ℝ => Real.exp (-(a / 2) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  -- For all y, |y|^k ≤ (2k/a)^k * ... even simpler: exp(t) ≥ t^k / k! for t ≥ 0!
  -- Take t = (a/2) * y^2 ≥ 0 => ((a/2) y^2)^k / k! ≤ exp((a/2) y^2)
  -- => |y|^(2k) * exp(-a y^2) ≤ k! / (a/2)^k * exp(-(a/2) y^2), and |y|^k ≤ 1 + y^(2k)!
  set C : ℝ := 1 + (k.factorial : ℝ) / (a / 2) ^ k
  refine Integrable.mono' (hg.const_mul C) ?_ ?_
  · exact ((continuous_pow k).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2))))).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsplit : Real.exp (-a * y ^ 2) = Real.exp (-(a / 2) * y ^ 2) * Real.exp (-(a / 2) * y ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow_le : |y| ^ k ≤ 1 + (y ^ 2) ^ k := by
      by_cases hy : |y| ≤ 1
      · have : |y| ^ k ≤ 1 := by
          calc |y| ^ k ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg y) hy k
            _ = 1 := one_pow k
        linarith [pow_nonneg (sq_nonneg y) k]
      · have hgt : 1 < |y| := not_le.mp hy
        have h1 : |y| ≤ y ^ 2 := by nlinarith [sq_abs y]
        have h2 : |y| ^ k ≤ (y ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg y) h1 k
        linarith
    have hexp_bound : (y ^ 2) ^ k * Real.exp (-(a / 2) * y ^ 2) ≤ (k.factorial : ℝ) / (a / 2) ^ k := by
      have ht : 0 ≤ (a / 2) * y ^ 2 := by positivity
      have hterm := Real.pow_div_factorial_le_exp ((a / 2) * y ^ 2) ht k
      have hmul_pos : 0 < Real.exp ((a / 2) * y ^ 2) := Real.exp_pos _
      have ha2 : 0 < (a / 2) ^ k := by positivity
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hterm
      have h1 : (y ^ 2) ^ k ≤ (k.factorial : ℝ) / (a / 2) ^ k * Real.exp ((a / 2) * y ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha2]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(a / 2) * y ^ 2)).le
      have hcancel : Real.exp ((a / 2) * y ^ 2) * Real.exp (-(a / 2) * y ^ 2) = 1 := by
        rw [← Real.exp_add, show (a / 2) * y ^ 2 + -(a / 2) * y ^ 2 = 0 by ring, Real.exp_zero]
      calc (y ^ 2) ^ k * Real.exp (-(a / 2) * y ^ 2)
          ≤ (k.factorial : ℝ) / (a / 2) ^ k * (Real.exp ((a / 2) * y ^ 2) * Real.exp (-(a / 2) * y ^ 2)) := by
            linarith
        _ = (k.factorial : ℝ) / (a / 2) ^ k := by rw [hcancel, mul_one]
    have h1_le : Real.exp (-(a / 2) * y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
    rw [abs_pow, hsplit]
    calc |y| ^ k * (Real.exp (-(a / 2) * y ^ 2) * Real.exp (-(a / 2) * y ^ 2))
        ≤ (1 + (y ^ 2) ^ k) * (Real.exp (-(a / 2) * y ^ 2) * Real.exp (-(a / 2) * y ^ 2)) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = Real.exp (-(a / 2) * y ^ 2) * Real.exp (-(a / 2) * y ^ 2) +
            ((y ^ 2) ^ k * Real.exp (-(a / 2) * y ^ 2)) * Real.exp (-(a / 2) * y ^ 2) := by ring
      _ ≤ 1 * Real.exp (-(a / 2) * y ^ 2) +
            ((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp (-(a / 2) * y ^ 2) := by
          nlinarith [Real.exp_pos (-(a / 2) * y ^ 2)]
      _ = C * Real.exp (-(a / 2) * y ^ 2) := by simp only [C]; ring

private lemma integral_odd_pow_gaussian (r : ℕ) {a : ℝ} :
    ∫ y : ℝ, y ^ (2 * r + 1) * Real.exp (-a * y ^ 2) = 0 := by
  have hneg : ∫ y : ℝ, (-y) ^ (2 * r + 1) * Real.exp (-a * (-y) ^ 2) =
      ∫ y : ℝ, y ^ (2 * r + 1) * Real.exp (-a * y ^ 2) :=
    MeasureTheory.integral_neg_eq_self (fun y : ℝ => y ^ (2 * r + 1) * Real.exp (-a * y ^ 2)) _
  have hodd : (fun y : ℝ => (-y) ^ (2 * r + 1) * Real.exp (-a * (-y) ^ 2)) =
      fun y : ℝ => -(y ^ (2 * r + 1) * Real.exp (-a * y ^ 2)) := by
    ext y; rw [neg_pow, Odd.neg_one_pow ⟨r, rfl⟩, neg_sq]; ring
  rw [hodd, MeasureTheory.integral_neg] at hneg
  linarith

private lemma integral_even_pow_gaussian (r : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ y : ℝ, y ^ (2 * r) * Real.exp (-a * y ^ 2) =
      ((2 * r).factorial : ℝ) / ((4 : ℝ) ^ r * (r.factorial : ℝ) * a ^ r) * √(Real.pi / a) := by
  induction r with
  | zero =>
    simpa using integral_gaussian a
  | succ k ih =>
    -- Integration by parts on ℝ: d/dy [y^(2k+1) * exp(-a y^2)] = (2k+1) y^(2k) exp(-a y^2) - 2a y^(2k+2) exp(-a y^2)
    have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ (2 * k + 1) * Real.exp (-a * t ^ 2))
        (((2 * k + 1 : ℕ) : ℝ) * y ^ (2 * k) * Real.exp (-a * y ^ 2) -
          2 * a * (y ^ (2 * (k + 1)) * Real.exp (-a * y ^ 2))) y := fun y => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * y ^ (2 * k)) y := by
        simpa using hasDerivAt_pow (2 * k + 1) y
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
          (Real.exp (-a * y ^ 2) * (-a * (2 * y))) y := by
        simpa using ((hasDerivAt_pow 2 y).const_mul (-a)).exp
      refine (h1.mul h2).congr_deriv ?_
      have hpow : y ^ (2 * (k + 1)) = y ^ (2 * k + 1) * y := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      rw [hpow]; ring
    have hint1 : Integrable (fun y : ℝ => ((2 * k + 1 : ℕ) : ℝ) * y ^ (2 * k) * Real.exp (-a * y ^ 2)) := by
      simpa [mul_assoc] using (integrable_pow_mul_gaussian (2 * k) ha).const_mul ((2 * k + 1 : ℕ) : ℝ)
    have hint2 : Integrable (fun y : ℝ => 2 * a * (y ^ (2 * (k + 1)) * Real.exp (-a * y ^ 2))) :=
      (integrable_pow_mul_gaussian (2 * (k + 1)) ha).const_mul (2 * a)
    -- Tail limits at ±∞ are 0
    have hlim_top : Tendsto (fun y : ℝ => y ^ (2 * k + 1) * Real.exp (-a * y ^ 2)) atTop (nhds 0) := by
      -- |y^(2k+1)| exp(-a y^2) ≤ (y^2)^(k+1) exp(-a y^2) ≤ (k+1)! / (a/2)^(k+1) * exp(-(a/2) y^2) → 0
      set C : ℝ := ((k + 1).factorial : ℝ) / (a / 2) ^ (k + 1)
      refine squeeze_zero_norm' (a := fun y => C * Real.exp (-(a / 2) * y ^ 2)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity)]
        have hpy : y ^ (2 * k + 1) ≤ (y ^ 2) ^ (k + 1) := by
          rw [← pow_mul]; exact pow_le_pow_right₀ hy (by omega)
        have hterm := Real.pow_div_factorial_le_exp ((a / 2) * y ^ 2) (by positivity) (k + 1)
        rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))] at hterm
        have h1 : (y ^ 2) ^ (k + 1) ≤ C * Real.exp ((a / 2) * y ^ 2) := by
          simp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
        have hsplit : Real.exp (-a * y ^ 2) = Real.exp (-(a / 2) * y ^ 2) * Real.exp (-(a / 2) * y ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hcancel : Real.exp ((a / 2) * y ^ 2) * Real.exp (-(a / 2) * y ^ 2) = 1 := by
          rw [← Real.exp_add, show (a / 2) * y ^ 2 + -(a / 2) * y ^ 2 = 0 by ring, Real.exp_zero]
        calc y ^ (2 * k + 1) * Real.exp (-a * y ^ 2)
            ≤ (y ^ 2) ^ (k + 1) * Real.exp (-a * y ^ 2) := mul_le_mul_of_nonneg_right hpy (Real.exp_pos _).le
          _ = ((y ^ 2) ^ (k + 1) * Real.exp (-(a / 2) * y ^ 2)) * Real.exp (-(a / 2) * y ^ 2) := by
              rw [hsplit]; ring
          _ ≤ (C * (Real.exp ((a / 2) * y ^ 2) * Real.exp (-(a / 2) * y ^ 2))) *
                Real.exp (-(a / 2) * y ^ 2) := by
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(a / 2) * y ^ 2)).le
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = C * Real.exp (-(a / 2) * y ^ 2) := by rw [hcancel, mul_one]
      · have harg : Tendsto (fun y : ℝ => -(a / 2) * y ^ 2) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_pow_atTop (by norm_num))
        simpa using (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_atBot.comp harg)
    have hlim_bot : Tendsto (fun y : ℝ => y ^ (2 * k + 1) * Real.exp (-a * y ^ 2)) atBot (nhds 0) := by
      have hneg : Tendsto (fun y : ℝ => -((-y) ^ (2 * k + 1) * Real.exp (-a * (-y) ^ 2))) atBot (nhds (-0)) :=
        (hlim_top.comp tendsto_neg_atBot_atTop).neg
      rw [neg_zero] at hneg
      refine hneg.congr fun y => ?_
      rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_sq]; ring
    have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2) hlim_bot hlim_top
    rw [sub_self, MeasureTheory.integral_sub hint1 hint2] at hftc
    have hrec : 2 * a * (∫ y : ℝ, y ^ (2 * (k + 1)) * Real.exp (-a * y ^ 2)) =
        ((2 * k + 1 : ℕ) : ℝ) * (∫ y : ℝ, y ^ (2 * k) * Real.exp (-a * y ^ 2)) := by
      rw [MeasureTheory.integral_const_mul] at hftc
      have h1 : ∫ y : ℝ, ((2 * k + 1 : ℕ) : ℝ) * y ^ (2 * k) * Real.exp (-a * y ^ 2) =
          ((2 * k + 1 : ℕ) : ℝ) * ∫ y : ℝ, y ^ (2 * k) * Real.exp (-a * y ^ 2) := by
        simp_rw [mul_assoc]
        exact MeasureTheory.integral_const_mul ((2 * k + 1 : ℕ) : ℝ)
          (fun y : ℝ => y ^ (2 * k) * Real.exp (-a * y ^ 2))
      linarith
    rw [ih] at hrec
    have hfac2 : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne_a : a ≠ 0 := ha.ne'
    have hne_4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hne_ak : a ^ k ≠ 0 := by positivity
    have hne_fk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hne_k1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [hfac2, hfk1, show (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k by ring,
      show a ^ (k + 1) = a * a ^ k by ring]
    have hval : ∫ y : ℝ, y ^ (2 * (k + 1)) * Real.exp (-a * y ^ 2) =
        (((2 * k + 1 : ℕ) : ℝ) *
          (((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) * a ^ k) * √(Real.pi / a))) /
        (2 * a) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [hval]
    push_cast
    field_simp [hne_a, hne_4, hne_ak, hne_fk, hne_k1]
    ring

-- Exact 1D Gaussian-Laguerre integral for all i ∈ ℕ, σ > 0, σ ≠ 4
private lemma integral_laguerre_neg_half_1d (i : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ4 : σ ≠ 4) (u : ℝ) :
    ∫ x : ℝ, genLaguerre i (-1 / 2) (2 * x ^ 2) * Real.exp (-(1 / 2) * σ * x ^ 2 + u * x) =
      √(2 * Real.pi / σ) * Real.exp (u ^ 2 / (2 * σ)) *
        (1 - 4 / σ) ^ i * genLaguerre i (-1 / 2) (2 * u ^ 2 / (σ ^ 2 - 4 * σ)) := by
  -- Change of variables x = y + u / σ
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => genLaguerre i (-1 / 2) (2 * x ^ 2) * Real.exp (-(1 / 2) * σ * x ^ 2 + u * x)) (u / σ)
  rw [← hshift]
  have hexp_sq : ∀ y : ℝ, -(1 / 2) * σ * (y + u / σ) ^ 2 + u * (y + u / σ) =
      u ^ 2 / (2 * σ) + (-(σ / 2) * y ^ 2) := fun y => by
    field_simp [hσ.ne']; ring
  simp_rw [hexp_sq, Real.exp_add]
  -- Expand genLaguerre i (-1/2) (2 * (y + u/σ)^2)
  have hexpand : ∀ y : ℝ,
      genLaguerre i (-1 / 2) (2 * (y + u / σ) ^ 2) *
        (Real.exp (u ^ 2 / (2 * σ)) * Real.exp (-(σ / 2) * y ^ 2)) =
      Real.exp (u ^ 2 / (2 * σ)) * (((2 * i).factorial : ℝ) / ((4 : ℝ) ^ i * (i.factorial : ℝ))) *
        ∑ k ∈ Finset.range (i + 1),
          (((-8 : ℝ) ^ k / (((i - k).factorial : ℝ) * ((2 * k).factorial : ℝ))) *
            ∑ j ∈ Finset.range (2 * k + 1),
              (((2 * k).choose j : ℝ) * (u / σ) ^ (2 * k - j)) *
                (y ^ j * Real.exp (-(σ / 2) * y ^ 2))) := fun y => by
    rw [genLaguerre_neg_half_eq]
    have hmul : ∀ k : ℕ, (4 : ℝ) ^ k * (-(2 * (y + u / σ) ^ 2)) ^ k =
        (-8 : ℝ) ^ k * (y + u / σ) ^ (2 * k) := fun k => by
      have : -(2 * (y + u / σ) ^ 2) = (-2) * (y + u / σ) ^ 2 := by ring
      rw [this, mul_pow, ← pow_mul, ← mul_assoc, ← mul_pow]; norm_num
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : (4 : ℝ) ^ k / (((i - k).factorial : ℝ) * ((2 * k).factorial : ℝ)) *
        (-(2 * (y + u / σ) ^ 2)) ^ k =
        ((-8 : ℝ) ^ k / (((i - k).factorial : ℝ) * ((2 * k).factorial : ℝ))) *
          (y + u / σ) ^ (2 * k) := by
      rw [div_mul_eq_mul_div, hmul k]; ring
    rw [add_pow y (u / σ) (2 * k)] at hk_eq
    rw [hk_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexpand]
  rw [MeasureTheory.integral_const_mul]
  have hint_inner : ∀ k ∈ Finset.range (i + 1),
      Integrable (fun y : ℝ =>
        ((-8 : ℝ) ^ k / (((i - k).factorial : ℝ) * ((2 * k).factorial : ℝ))) *
          ∑ j ∈ Finset.range (2 * k + 1),
            (((2 * k).choose j : ℝ) * (u / σ) ^ (2 * k - j)) *
              (y ^ j * Real.exp (-(σ / 2) * y ^ 2))) := fun k _ =>
    (integrable_finsetSum _ fun j _ =>
      (integrable_pow_mul_gaussian j (by linarith)).const_mul _).const_mul _
  rw [MeasureTheory.integral_finsetSum _ hint_inner]
  have hterm_k : ∀ k ∈ Finset.range (i + 1),
      ∫ y : ℝ, ((-8 : ℝ) ^ k / (((i - k).factorial : ℝ) * ((2 * k).factorial : ℝ))) *
          ∑ j ∈ Finset.range (2 * k + 1),
            (((2 * k).choose j : ℝ) * (u / σ) ^ (2 * k - j)) *
              (y ^ j * Real.exp (-(σ / 2) * y ^ 2)) =
      √(2 * Real.pi / σ) *
        ∑ r ∈ Finset.range (k + 1),
          ((-8 * u ^ 2 / σ ^ 2) ^ (k - r) / ((2 * (k - r)).factorial : ℝ)) *
          ((-4 / σ) ^ r / (((i - k).factorial : ℝ) * (r.factorial : ℝ))) := by
    intro k _
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun j _ =>
        (integrable_pow_mul_gaussian j (by linarith)).const_mul _]
    simp_rw [MeasureTheory.integral_const_mul]
    -- Split sum over j ∈ range (2k + 1) into even j = 2r (r ∈ range (k + 1)) and odd j = 2r + 1 (0!)
    have heven_split : ∀ (K : ℕ) (f : ℕ → ℝ), (∀ r, f (2 * r + 1) = 0) →
        ∑ j ∈ Finset.range (2 * K + 1), f j = ∑ r ∈ Finset.range (K + 1), f (2 * r) := by
      intro K f hodd
      induction K with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, hodd m, add_zero, ihm,
          show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Finset.sum_range_succ (fun r => f (2 * r)) (m + 1)]
    rw [heven_split k _ (fun r => by rw [integral_odd_pow_gaussian r, mul_zero])]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [integral_even_pow_gaussian r (by linarith : 0 < σ / 2)]
    have hsqrt : √(Real.pi / (σ / 2)) = √(2 * Real.pi / σ) := by congr 1; ring
    rw [hsqrt]
    have hch := Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 2 * k by omega)
    have hchr : ((2 * k).choose (2 * r) : ℝ) * ((2 * r).factorial : ℝ) * ((2 * k - 2 * r).factorial : ℝ) =
        ((2 * k).factorial : ℝ) := by exact_mod_cast hch
    have h2sub : 2 * k - 2 * r = 2 * (k - r) := by omega
    rw [h2sub] at hchr ⊢
    have hne1 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((2 * (k - r)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : ((i - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_σ : σ ≠ 0 := hσ.ne'
    have hne_4r : (4 : ℝ) ^ r ≠ 0 := by positivity
    have hne_σr : (σ / 2) ^ r ≠ 0 := by positivity
    have hne_σ2kr : σ ^ (2 * (k - r)) ≠ 0 := by positivity
    have hpow8 : (-8 : ℝ) ^ k = (-8 : ℝ) ^ (k - r) * (-8 : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrk]
    have hch_eq : ((2 * k).choose (2 * r) : ℝ) =
        ((2 * k).factorial : ℝ) / (((2 * r).factorial : ℝ) * ((2 * (k - r)).factorial : ℝ)) := by
      field_simp [hne2, hne3]; linarith
    rw [hch_eq, hpow8]
    have hu_pow : (u / σ) ^ (2 * (k - r)) = (u ^ 2 / σ ^ 2) ^ (k - r) := by
      rw [div_pow, div_pow, pow_mul, pow_mul]
    rw [hu_pow]
    have h8u : (-8 : ℝ) ^ (k - r) * (u ^ 2 / σ ^ 2) ^ (k - r) = (-8 * u ^ 2 / σ ^ 2) ^ (k - r) := by
      rw [← mul_pow]; congr 1; ring
    have h8r : (-8 : ℝ) ^ r / ((4 : ℝ) ^ r * (σ / 2) ^ r) = (-4 / σ) ^ r := by
      rw [← mul_pow, ← div_pow]; congr 1; field_simp [hne_σ]; ring
    calc (-8 : ℝ) ^ (k - r) * (-8 : ℝ) ^ r / (↑(i - k).factorial * ↑(2 * k).factorial) *
          (↑(2 * k).factorial / (↑(2 * r).factorial * ↑(2 * (k - r)).factorial) *
            (u ^ 2 / σ ^ 2) ^ (k - r) *
            (↑(2 * r).factorial / (4 ^ r * ↑r.factorial * (σ / 2) ^ r) * √(2 * Real.pi / σ)))
        = √(2 * Real.pi / σ) *
          (((-8 : ℝ) ^ (k - r) * (u ^ 2 / σ ^ 2) ^ (k - r)) / ↑(2 * (k - r)).factorial *
           (((-8 : ℝ) ^ r / (4 ^ r * (σ / 2) ^ r)) / (↑(i - k).factorial * ↑r.factorial))) := by
          field_simp [hne1, hne2, hne3, hne4, hne5, hne_4r, hne_σr]
      _ = _ := by rw [h8u, h8r]
  rw [Finset.sum_congr rfl hterm_k, ← Finset.mul_sum]
  -- Swap sums over (k, r) to (m = k - r, r) and apply binomial theorem!
  have hswap : ∑ k ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (k + 1),
        ((-8 * u ^ 2 / σ ^ 2) ^ (k - r) / ((2 * (k - r)).factorial : ℝ)) *
        ((-4 / σ) ^ r / (((i - k).factorial : ℝ) * (r.factorial : ℝ))) =
      ∑ m ∈ Finset.range (i + 1),
        ((-8 * u ^ 2 / σ ^ 2) ^ m / ((2 * m).factorial : ℝ)) *
          ∑ r ∈ Finset.range (i - m + 1),
            (-4 / σ) ^ r / (((i - m - r).factorial : ℝ) * (r.factorial : ℝ)) := by
    have hdouble : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ),
        ∑ a ∈ s, ∑ b ∈ t a, f a b = ∑ p ∈ s.sigma t, f p.1 p.2 :=
      fun s t f => Finset.sum_sigma' s t f
    simp_rw [Finset.mul_sum]
    rw [hdouble, hdouble]
    refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, r⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · rintro ⟨k₁, r₁⟩ hp₁ ⟨k₂, r₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hkr, hr⟩; have hk : k₁ = k₂ := by omega
      subst hk; subst hr; rfl
    · rintro ⟨m, r⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨m + r, r⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
    · rintro ⟨k, r⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hsub : i - (k - r) - r = i - k := by omega
      rw [hsub]
  -- Apply binomial theorem to the inner sum over r
  have hbinom : ∀ m ∈ Finset.range (i + 1),
      ∑ r ∈ Finset.range (i - m + 1),
        (-4 / σ) ^ r / (((i - m - r).factorial : ℝ) * (r.factorial : ℝ)) =
      (1 - 4 / σ) ^ (i - m) / ((i - m).factorial : ℝ) := by
    intro m _
    have hp := add_pow (-4 / σ) (1 : ℝ) (i - m)
    rw [show -4 / σ + 1 = 1 - 4 / σ by ring] at hp
    have hfim : ((i - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hp, Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrim : r ≤ i - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hch := Nat.choose_mul_factorial_mul_factorial hrim
    have hchr : ((i - m).choose r : ℝ) * (r.factorial : ℝ) * ((i - m - r).factorial : ℝ) =
        ((i - m).factorial : ℝ) := by exact_mod_cast hch
    have hfr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfimr : ((i - m - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [one_pow, mul_one]
    field_simp [hfim, hfr, hfimr]
    rw [show -(4 / σ) = -4 / σ by ring]
    calc (-4 / σ) ^ r * ((i - m).factorial : ℝ)
        = (-4 / σ) ^ r * (((i - m).choose r : ℝ) * (r.factorial : ℝ) * ((i - m - r).factorial : ℝ)) := by
            rw [hchr]
      _ = _ := by ring
  rw [hswap]
  have hRHS_eq : genLaguerre i (-1 / 2) (2 * u ^ 2 / (σ ^ 2 - 4 * σ)) =
      (((2 * i).factorial : ℝ) / ((4 : ℝ) ^ i * (i.factorial : ℝ))) *
        ∑ m ∈ Finset.range (i + 1),
          ((4 : ℝ) ^ m / (((i - m).factorial : ℝ) * ((2 * m).factorial : ℝ))) *
            (-(2 * u ^ 2 / (σ ^ 2 - 4 * σ))) ^ m := genLaguerre_neg_half_eq i _
  rw [hRHS_eq]
  have h1m4 : 1 - 4 / σ ≠ 0 := by
    intro h0; apply hσ4; field_simp [hσ.ne'] at h0; linarith
  have hsum_final :
      ∑ m ∈ Finset.range (i + 1),
        ((-8 * u ^ 2 / σ ^ 2) ^ m / ((2 * m).factorial : ℝ)) *
          ((1 - 4 / σ) ^ (i - m) / ((i - m).factorial : ℝ)) =
      (1 - 4 / σ) ^ i *
        ∑ m ∈ Finset.range (i + 1),
          ((4 : ℝ) ^ m / (((i - m).factorial : ℝ) * ((2 * m).factorial : ℝ))) *
            (-(2 * u ^ 2 / (σ ^ 2 - 4 * σ))) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow_i : (1 - 4 / σ) ^ i = (1 - 4 / σ) ^ (i - m) * (1 - 4 / σ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmi]
    rw [hpow_i]
    have hratio : (1 - 4 / σ) ^ m * ((4 : ℝ) ^ m * (-(2 * u ^ 2 / (σ ^ 2 - 4 * σ))) ^ m) =
        (-8 * u ^ 2 / σ ^ 2) ^ m := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      have hden : σ ^ 2 - 4 * σ ≠ 0 := by
        intro h0; apply hσ4; nlinarith [hσ]
      field_simp [hσ.ne', hden]
      ring
    calc (-8 * u ^ 2 / σ ^ 2) ^ m / ↑(2 * m).factorial * ((1 - 4 / σ) ^ (i - m) / ↑(i - m).factorial)
        = (1 - 4 / σ) ^ (i - m) / (↑(i - m).factorial * ↑(2 * m).factorial) *
            (-8 * u ^ 2 / σ ^ 2) ^ m := by ring
      _ = (1 - 4 / σ) ^ (i - m) / (↑(i - m).factorial * ↑(2 * m).factorial) *
            ((1 - 4 / σ) ^ m * ((4 : ℝ) ^ m * (-(2 * u ^ 2 / (σ ^ 2 - 4 * σ))) ^ m)) := by
            rw [hratio]
      _ = _ := by ring
  calc Real.exp (u ^ 2 / (2 * σ)) * (↑(2 * i).factorial / (4 ^ i * ↑i.factorial)) *
        (√(2 * Real.pi / σ) *
          ∑ m ∈ Finset.range (i + 1),
            (-8 * u ^ 2 / σ ^ 2) ^ m / ↑(2 * m).factorial *
              ∑ r ∈ Finset.range (i - m + 1),
                (-4 / σ) ^ r / (↑(i - m - r).factorial * ↑r.factorial))
      = Real.exp (u ^ 2 / (2 * σ)) * (↑(2 * i).factorial / (4 ^ i * ↑i.factorial)) *
        (√(2 * Real.pi / σ) *
          ∑ m ∈ Finset.range (i + 1),
            (-8 * u ^ 2 / σ ^ 2) ^ m / ↑(2 * m).factorial *
              ((1 - 4 / σ) ^ (i - m) / ↑(i - m).factorial)) := by
        congr 2; exact Finset.sum_congr rfl fun m hm => by rw [hbinom m hm]
    _ = _ := by rw [hsum_final]; ring

/-- **Claim `c004` (Fock Schur Complement, Exact 2D Laguerre–Gaussian Integral for all $n \in \mathbb{N}$,
and Repaired Binomial Husimi Mixture, Eqs. (35), (155)–(162))**:
1. **Block Schur complement identity (Eqs. (155)–(158))**: For any symmetric block precision matrix
   $M = \begin{pmatrix} A & B \\ B^\mathsf{T} & D \end{pmatrix}$ with invertible $D$ and Schur
   complement $S = A - B D^{-1} B^\mathsf{T}$, completing the square in the non-Fock variables $y$
   gives exact separation
   $-\frac{1}{2}\langle x, A x\rangle - \langle x, B y\rangle - \frac{1}{2}\langle y, D y\rangle +
   \langle u_x, x\rangle + \langle u_y, y\rangle =
   -\frac{1}{2}\langle x, S x\rangle + \langle u_x - B D^{-1} u_y, x\rangle +
   \frac{1}{2}\langle u_y, D^{-1} u_y\rangle - \frac{1}{2}\langle y - y^*, D(y - y^*)\rangle$.
2. **Exact 2D Laguerre–Gaussian Fock integral for all $n \in \mathbb{N}$ (Eqs. (35), (159), (160))**:
   For every $n \in \mathbb{N}$, $\sigma_x, \sigma_p > 0$ ($\sigma_x, \sigma_p \neq 4$), and $u_x, u_p \in \mathbb{R}$,
   $$\int_{\mathbb{R}^2} L_n(2(x^2 + p^2)) \exp\!\left(-\frac{1}{2}(\sigma_x x^2 + \sigma_p p^2) + u_x x + u_p p\right)\,dx\,dp$$
   $$= \sqrt{\frac{2\pi}{\sigma_x}}\sqrt{\frac{2\pi}{\sigma_p}} e^{\frac{u_x^2}{2\sigma_x}} e^{\frac{u_p^2}{2\sigma_p}}
   \sum_{i=0}^n \left(1 - \frac{4}{\sigma_x}\right)^i \left(1 - \frac{4}{\sigma_p}\right)^{n-i}
   L_i^{(-1/2)}\!\left(\frac{2 u_x^2}{\sigma_x^2 - 4\sigma_x}\right)
   L_{n-i}^{(-1/2)}\!\left(\frac{2 u_p^2}{\sigma_p^2 - 4\sigma_p}\right).$$
3. **Repaired equal-singular-value binomial Husimi mixture (repairing Eq. (162))**:
   When $\sigma_x = \sigma_p = \sigma > 0$ ($\sigma \neq 4$) and $p_{\mathrm{det}} = \sigma / 4$,
   the Fock probability prefactor satisfies the exact identity for all $n \in \mathbb{N}$:
   $$\frac{(-1)^n}{\pi} \int_{\mathbb{R}^2} L_n(2(x^2 + p^2)) \exp\!\left(-\frac{\sigma}{2}(x^2 + p^2) + u_x x + u_p p\right)\,dx\,dp$$
   $$= \frac{2\pi}{\sigma} e^{\frac{u_x^2 + u_p^2}{2\sigma}} e^{\frac{u_x^2 + u_p^2}{\sigma^2}} \frac{1}{p_{\mathrm{det}}^n}
   \sum_{k=0}^n \binom{n}{k} (1 - p_{\mathrm{det}})^{n - k} p_{\mathrm{det}}^k Q_k\!\left(\frac{u_x}{\sigma / 2}, \frac{u_p}{\sigma / 2}\right),$$
   and in the matched limit $\sigma \to 4$ ($p_{\mathrm{det}} \to 1$), the binomial mixture
   collapses to the pure $n$-photon Husimi function $Q_n(u_x/2, u_p/2)$. -/
public theorem fock_schur_complement_laguerre_integral_and_repaired_husimi_eq35_eq155_eq162 :
    (∀ {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin a) (Fin b) ℝ)
      (D Dinv : Matrix (Fin b) (Fin b) ℝ) (x ux : Fin a → ℝ) (y uy : Fin b → ℝ),
      D.transpose = D → D * Dinv = 1 → Dinv * D = 1 →
      let S := A - B * Dinv * B.transpose
      let ystar := Dinv.mulVec (uy - B.transpose.mulVec x)
      (-(1 / 2) * dotProduct x (A.mulVec x) - dotProduct x (B.mulVec y) -
        (1 / 2) * dotProduct y (D.mulVec y) + dotProduct ux x + dotProduct uy y) =
      (-(1 / 2) * dotProduct x (S.mulVec x) + dotProduct (ux - B.mulVec (Dinv.mulVec uy)) x +
        (1 / 2) * dotProduct uy (Dinv.mulVec uy) -
        (1 / 2) * dotProduct (y - ystar) (D.mulVec (y - ystar)))) ∧
    (∀ (n : ℕ) (σx σp ux up : ℝ), 0 < σx → 0 < σp → σx ≠ 4 → σp ≠ 4 →
      ∫ z : ℝ × ℝ, genLaguerre n 0 (2 * (z.1 ^ 2 + z.2 ^ 2)) *
          Real.exp (-(1 / 2) * (σx * z.1 ^ 2 + σp * z.2 ^ 2) + ux * z.1 + up * z.2) =
        √(2 * Real.pi / σx) * √(2 * Real.pi / σp) *
          Real.exp (ux ^ 2 / (2 * σx)) * Real.exp (up ^ 2 / (2 * σp)) *
          ∑ i ∈ Finset.range (n + 1),
            (1 - 4 / σx) ^ i * (1 - 4 / σp) ^ (n - i) *
              genLaguerre i (-1 / 2) (2 * ux ^ 2 / (σx ^ 2 - 4 * σx)) *
              genLaguerre (n - i) (-1 / 2) (2 * up ^ 2 / (σp ^ 2 - 4 * σp))) ∧
    (∀ (n : ℕ) (σ ux up : ℝ), 0 < σ → σ ≠ 4 →
      let pdet := σ / 4
      ((-1 : ℝ) ^ n / Real.pi) *
        (∫ z : ℝ × ℝ, genLaguerre n 0 (2 * (z.1 ^ 2 + z.2 ^ 2)) *
          Real.exp (-(1 / 2) * (σ * z.1 ^ 2 + σ * z.2 ^ 2) + ux * z.1 + up * z.2)) =
        (2 * Real.pi / σ) * Real.exp ((ux ^ 2 + up ^ 2) / (2 * σ)) *
          Real.exp ((ux ^ 2 + up ^ 2) / σ ^ 2) * (1 / pdet ^ n) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (1 - pdet) ^ (n - k) * pdet ^ k *
              fockHusimiQ k (ux / (σ / 2)) (up / (σ / 2))) ∧
    (∀ (n : ℕ) (ux up : ℝ),
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (1 - (1 : ℝ)) ^ (n - k) * (1 : ℝ) ^ k *
          fockHusimiQ k (ux / 2) (up / 2) = fockHusimiQ n (ux / 2) (up / 2)) := by
  have h2d : ∀ (n : ℕ) (σx σp ux up : ℝ), 0 < σx → 0 < σp → σx ≠ 4 → σp ≠ 4 →
      ∫ z : ℝ × ℝ, genLaguerre n 0 (2 * (z.1 ^ 2 + z.2 ^ 2)) *
          Real.exp (-(1 / 2) * (σx * z.1 ^ 2 + σp * z.2 ^ 2) + ux * z.1 + up * z.2) =
        √(2 * Real.pi / σx) * √(2 * Real.pi / σp) *
          Real.exp (ux ^ 2 / (2 * σx)) * Real.exp (up ^ 2 / (2 * σp)) *
          ∑ i ∈ Finset.range (n + 1),
            (1 - 4 / σx) ^ i * (1 - 4 / σp) ^ (n - i) *
              genLaguerre i (-1 / 2) (2 * ux ^ 2 / (σx ^ 2 - 4 * σx)) *
              genLaguerre (n - i) (-1 / 2) (2 * up ^ 2 / (σp ^ 2 - 4 * σp)) := by
    intro n σx σp ux up hσx hσp hσx4 hσp4
    have hsplit_fn : (fun z : ℝ × ℝ => genLaguerre n 0 (2 * (z.1 ^ 2 + z.2 ^ 2)) *
        Real.exp (-(1 / 2) * (σx * z.1 ^ 2 + σp * z.2 ^ 2) + ux * z.1 + up * z.2)) =
        fun z : ℝ × ℝ => ∑ i ∈ Finset.range (n + 1),
          (genLaguerre i (-1 / 2) (2 * z.1 ^ 2) * Real.exp (-(1 / 2) * σx * z.1 ^ 2 + ux * z.1)) *
          (genLaguerre (n - i) (-1 / 2) (2 * z.2 ^ 2) * Real.exp (-(1 / 2) * σp * z.2 ^ 2 + up * z.2)) := by
      ext ⟨x, p⟩
      have hadd := (genLaguerre_add_theorem n (-1 / 2) (-1 / 2) (2 * x ^ 2) (2 * p ^ 2)).symm
      rw [show (-1 / 2 : ℝ) + -1 / 2 + 1 = 0 by norm_num,
        show 2 * x ^ 2 + 2 * p ^ 2 = 2 * (x ^ 2 + p ^ 2) by ring] at hadd
      rw [hadd, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp : Real.exp (-(1 / 2) * (σx * x ^ 2 + σp * p ^ 2) + ux * x + up * p) =
          Real.exp (-(1 / 2) * σx * x ^ 2 + ux * x) * Real.exp (-(1 / 2) * σp * p ^ 2 + up * p) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    -- Integrability of each 1D Laguerre * shifted Gaussian factor
    have hint1d : ∀ (k : ℕ) (σ u : ℝ), 0 < σ →
        Integrable (fun x : ℝ => genLaguerre k (-1 / 2) (2 * x ^ 2) *
          Real.exp (-(1 / 2) * σ * x ^ 2 + u * x)) := by
      intro k σ u hσ
      have hdom : ∀ x : ℝ,
          Real.exp (-(1 / 2) * σ * x ^ 2 + u * x) ≤
            Real.exp (u ^ 2 / σ) * Real.exp (-(σ / 4) * x ^ 2) := fun x => by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq : 0 ≤ (σ / 4) * (x - 2 * u / σ) ^ 2 := by positivity
        have hid : u ^ 2 / σ + -(σ / 4) * x ^ 2 - (-(1 / 2) * σ * x ^ 2 + u * x) =
            (σ / 4) * (x - 2 * u / σ) ^ 2 := by field_simp [hσ.ne']; ring
        linarith
      have hcont : Continuous (fun x : ℝ => genLaguerre k (-1 / 2) (2 * x ^ 2) *
          Real.exp (-(1 / 2) * σ * x ^ 2 + u * x)) := by
        unfold genLaguerre
        refine (continuous_finsetSum _ fun m _ => ?_).mul (by fun_prop)
        fun_prop
      have hmaj : Integrable (fun x : ℝ =>
          ∑ m ∈ Finset.range (k + 1),
            (|risingFac (-1 / 2 + (m : ℝ) + 1) (k - m) / ((k - m).factorial : ℝ) *
                ((-2 : ℝ) ^ m / (m.factorial : ℝ))| * Real.exp (u ^ 2 / σ)) *
              (x ^ (2 * m) * Real.exp (-(σ / 4) * x ^ 2))) :=
        integrable_finsetSum _ fun m _ =>
          (integrable_pow_mul_gaussian (2 * m) (by linarith)).const_mul _
      refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      unfold genLaguerre
      have htri : |∑ m ∈ Finset.range (k + 1),
            risingFac (-1 / 2 + (m : ℝ) + 1) (k - m) / ((k - m).factorial : ℝ) *
              ((-(2 * x ^ 2)) ^ m / (m.factorial : ℝ))| ≤
          ∑ m ∈ Finset.range (k + 1),
            |risingFac (-1 / 2 + (m : ℝ) + 1) (k - m) / ((k - m).factorial : ℝ) *
              ((-2 : ℝ) ^ m / (m.factorial : ℝ))| * x ^ (2 * m) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        have hrew : risingFac (-1 / 2 + (m : ℝ) + 1) (k - m) / ((k - m).factorial : ℝ) *
              ((-(2 * x ^ 2)) ^ m / (m.factorial : ℝ)) =
            (risingFac (-1 / 2 + (m : ℝ) + 1) (k - m) / ((k - m).factorial : ℝ) *
              ((-2 : ℝ) ^ m / (m.factorial : ℝ))) * x ^ (2 * m) := by
          rw [show -(2 * x ^ 2) = (-2) * x ^ 2 by ring, mul_pow, ← pow_mul]; ring
        rw [hrew, abs_mul, abs_of_nonneg (show 0 ≤ x ^ (2 * m) by rw [pow_mul]; positivity)]
      calc |∑ m ∈ Finset.range (k + 1),
              risingFac (-1 / 2 + ↑m + 1) (k - m) / ↑(k - m).factorial *
                ((-(2 * x ^ 2)) ^ m / ↑m.factorial)| *
            Real.exp (-(1 / 2) * σ * x ^ 2 + u * x)
          ≤ (∑ m ∈ Finset.range (k + 1),
              |risingFac (-1 / 2 + ↑m + 1) (k - m) / ↑(k - m).factorial *
                ((-2 : ℝ) ^ m / ↑m.factorial)| * x ^ (2 * m)) *
            (Real.exp (u ^ 2 / σ) * Real.exp (-(σ / 4) * x ^ 2)) :=
            mul_le_mul htri (hdom x) (Real.exp_pos _).le (Finset.sum_nonneg fun m _ => by
              have : 0 ≤ x ^ (2 * m) := by rw [pow_mul]; positivity
              positivity)
        _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit_fn, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.integral_finsetSum _ fun i _ =>
        (hint1d i σx ux hσx).mul_prod (hint1d (n - i) σp up hσp)]
    have hprod_term : ∀ i ∈ Finset.range (n + 1),
        ∫ z : ℝ × ℝ,
          (genLaguerre i (-1 / 2) (2 * z.1 ^ 2) * Real.exp (-(1 / 2) * σx * z.1 ^ 2 + ux * z.1)) *
          (genLaguerre (n - i) (-1 / 2) (2 * z.2 ^ 2) * Real.exp (-(1 / 2) * σp * z.2 ^ 2 + up * z.2))
          ∂volume.prod volume =
        (∫ x : ℝ, genLaguerre i (-1 / 2) (2 * x ^ 2) * Real.exp (-(1 / 2) * σx * x ^ 2 + ux * x)) *
        (∫ p : ℝ, genLaguerre (n - i) (-1 / 2) (2 * p ^ 2) * Real.exp (-(1 / 2) * σp * p ^ 2 + up * p)) :=
      fun i _ => MeasureTheory.integral_prod_mul (μ := volume) (ν := volume)
        (fun x : ℝ => genLaguerre i (-1 / 2) (2 * x ^ 2) * Real.exp (-(1 / 2) * σx * x ^ 2 + ux * x))
        (fun p : ℝ => genLaguerre (n - i) (-1 / 2) (2 * p ^ 2) * Real.exp (-(1 / 2) * σp * p ^ 2 + up * p))
    rw [Finset.sum_congr rfl hprod_term]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_laguerre_neg_half_1d i hσx hσx4 ux,
      integral_laguerre_neg_half_1d (n - i) hσp hσp4 up]
    ring
  refine ⟨?_, h2d, ?_, ?_⟩
  · -- Part 1: Block Schur complement completing the square
    intro a b A B D Dinv x ux y uy hDsymm hDDinv hDinvD
    have hDinv_symm : Dinv.transpose = Dinv := by
      calc Dinv.transpose = Dinv.transpose * (D * Dinv) := by rw [hDDinv, Matrix.mul_one]
        _ = (Dinv.transpose * D.transpose) * Dinv := by rw [hDsymm, Matrix.mul_assoc]
        _ = (D * Dinv).transpose * Dinv := by rw [← Matrix.transpose_mul]
        _ = Dinv := by rw [hDDinv, Matrix.transpose_one, Matrix.one_mul]
    set ystar := Dinv.mulVec (uy - B.transpose.mulVec x)
    have hDystar : D.mulVec ystar = uy - B.transpose.mulVec x := by
      simp only [ystar, Matrix.mulVec_mulVec, hDDinv, Matrix.one_mulVec]
    have hsym_dot : ∀ u v : Fin b → ℝ, dotProduct u (D.mulVec v) = dotProduct v (D.mulVec u) := by
      intro u v
      calc dotProduct u (D.mulVec v) = dotProduct (D.transpose.mulVec u) v := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (D.mulVec u) v := by rw [hDsymm]
        _ = dotProduct v (D.mulVec u) := dotProduct_comm _ _
    have hB_dot : ∀ u : Fin a → ℝ, ∀ v : Fin b → ℝ,
        dotProduct u (B.mulVec v) = dotProduct (B.transpose.mulVec u) v := fun u v => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hDinv_dot : ∀ u v : Fin b → ℝ, dotProduct u (Dinv.mulVec v) = dotProduct v (Dinv.mulVec u) := by
      intro u v
      calc dotProduct u (Dinv.mulVec v) = dotProduct (Dinv.transpose.mulVec u) v := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (Dinv.mulVec u) v := by rw [hDinv_symm]
        _ = dotProduct v (Dinv.mulVec u) := dotProduct_comm _ _
    have hquad : dotProduct (y - ystar) (D.mulVec (y - ystar)) =
        dotProduct y (D.mulVec y) - 2 * dotProduct y (uy - B.transpose.mulVec x) +
        dotProduct (uy - B.transpose.mulVec x) (Dinv.mulVec (uy - B.transpose.mulVec x)) := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        hsym_dot ystar y, hDystar]
      have hys : dotProduct ystar (uy - B.transpose.mulVec x) =
          dotProduct (uy - B.transpose.mulVec x) (Dinv.mulVec (uy - B.transpose.mulVec x)) := by
        rw [dotProduct_comm]
      rw [hys]; ring
    have hexpand_S : dotProduct x ((A - B * Dinv * B.transpose).mulVec x) =
        dotProduct x (A.mulVec x) -
          dotProduct (B.transpose.mulVec x) (Dinv.mulVec (B.transpose.mulVec x)) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hB_dot]
    have hexpand_uy : dotProduct (uy - B.transpose.mulVec x) (Dinv.mulVec (uy - B.transpose.mulVec x)) =
        dotProduct uy (Dinv.mulVec uy) - 2 * dotProduct (B.transpose.mulVec x) (Dinv.mulVec uy) +
          dotProduct (B.transpose.mulVec x) (Dinv.mulVec (B.transpose.mulVec x)) := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        hDinv_dot uy (B.transpose.mulVec x)]
      ring
    have hy_uy : dotProduct y (uy - B.transpose.mulVec x) =
        dotProduct uy y - dotProduct x (B.mulVec y) := by
      rw [dotProduct_sub, dotProduct_comm y uy, dotProduct_comm y, ← hB_dot]
    have hux_sub : dotProduct (ux - B.mulVec (Dinv.mulVec uy)) x =
        dotProduct ux x - dotProduct (B.transpose.mulVec x) (Dinv.mulVec uy) := by
      rw [sub_dotProduct, dotProduct_comm (B.mulVec _) x, hB_dot]
    dsimp only
    rw [hquad, hexpand_S, hexpand_uy, hy_uy, hux_sub]; ring
  · -- Part 3: Repaired equal-singular-value binomial Husimi mixture
    intro n σ ux up hσ hσ4
    rw [h2d n σ σ ux up hσ hσ hσ4 hσ4]
    have hsqrt_sq : √(2 * Real.pi / σ) * √(2 * Real.pi / σ) = 2 * Real.pi / σ :=
      Real.mul_self_sqrt (by positivity)
    have hexp_sum : Real.exp (ux ^ 2 / (2 * σ)) * Real.exp (up ^ 2 / (2 * σ)) =
        Real.exp ((ux ^ 2 + up ^ 2) / (2 * σ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsum_lag : ∑ i ∈ Finset.range (n + 1),
        (1 - 4 / σ) ^ i * (1 - 4 / σ) ^ (n - i) *
          genLaguerre i (-1 / 2) (2 * ux ^ 2 / (σ ^ 2 - 4 * σ)) *
          genLaguerre (n - i) (-1 / 2) (2 * up ^ 2 / (σ ^ 2 - 4 * σ)) =
        (1 - 4 / σ) ^ n * genLaguerre n 0 (2 * (ux ^ 2 + up ^ 2) / (σ ^ 2 - 4 * σ)) := by
      have hfactor : ∀ i ∈ Finset.range (n + 1),
          (1 - 4 / σ) ^ i * (1 - 4 / σ) ^ (n - i) *
            genLaguerre i (-1 / 2) (2 * ux ^ 2 / (σ ^ 2 - 4 * σ)) *
            genLaguerre (n - i) (-1 / 2) (2 * up ^ 2 / (σ ^ 2 - 4 * σ)) =
          (1 - 4 / σ) ^ n * (genLaguerre i (-1 / 2) (2 * ux ^ 2 / (σ ^ 2 - 4 * σ)) *
            genLaguerre (n - i) (-1 / 2) (2 * up ^ 2 / (σ ^ 2 - 4 * σ))) := by
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← pow_add, Nat.add_sub_cancel' hin]; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum,
        genLaguerre_add_theorem n (-1 / 2) (-1 / 2),
        show (-1 / 2 : ℝ) + -1 / 2 + 1 = 0 by norm_num,
        show 2 * ux ^ 2 / (σ ^ 2 - 4 * σ) + 2 * up ^ 2 / (σ ^ 2 - 4 * σ) =
          2 * (ux ^ 2 + up ^ 2) / (σ ^ 2 - 4 * σ) by ring]
    rw [hsum_lag, genLaguerre_zero_eq]
    have hden_ne : σ ^ 2 - 4 * σ ≠ 0 := by intro h0; apply hσ4; nlinarith [hσ]
    have hpdet_ne : σ / 4 ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hstep_k : ∀ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ n / Real.pi * ((1 - 4 / σ) ^ n *
          ((n.choose k : ℝ) * ((-(2 * (ux ^ 2 + up ^ 2) / (σ ^ 2 - 4 * σ))) ^ k / (k.factorial : ℝ)))) =
        Real.exp ((ux ^ 2 + up ^ 2) / σ ^ 2) * (1 / (σ / 4) ^ n) *
          ((n.choose k : ℝ) * (1 - σ / 4) ^ (n - k) * (σ / 4) ^ k *
            fockHusimiQ k (ux / (σ / 2)) (up / (σ / 2))) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold fockHusimiQ
      have hxy : (ux / (σ / 2)) ^ 2 + (up / (σ / 2)) ^ 2 = 4 * (ux ^ 2 + up ^ 2) / σ ^ 2 := by
        field_simp [hσ.ne']; ring
      rw [hxy]
      have hexp_c : Real.exp ((ux ^ 2 + up ^ 2) / σ ^ 2) *
          Real.exp (-(4 * (ux ^ 2 + up ^ 2) / σ ^ 2) / 4) = 1 := by
        rw [← Real.exp_add]
        have : (ux ^ 2 + up ^ 2) / σ ^ 2 + -(4 * (ux ^ 2 + up ^ 2) / σ ^ 2) / 4 = 0 := by ring
        rw [this, Real.exp_zero]
      have hsign : (-1 : ℝ) ^ n * (1 - 4 / σ) ^ n = ((4 - σ) / σ) ^ n := by
        rw [← mul_pow]; congr 1; field_simp [hσ.ne']; ring
      have hsplit_n : ((4 - σ) / σ) ^ n = ((4 - σ) / σ) ^ (n - k) * ((4 - σ) / σ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      have hk_cancel : ((4 - σ) / σ) ^ k * (-(2 * (ux ^ 2 + up ^ 2) / (σ ^ 2 - 4 * σ))) ^ k =
          (2 * (ux ^ 2 + up ^ 2) / σ ^ 2) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [hσ.ne', hden_ne]; ring
      have hnk_eq : ((4 - σ) / σ) ^ (n - k) = (1 - σ / 4) ^ (n - k) * (σ / 4) ^ k / (σ / 4) ^ n := by
        have h1 : (σ / 4) ^ n = (σ / 4) ^ (n - k) * (σ / 4) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [h1, mul_div_mul_right _ _ (pow_ne_zero k hpdet_ne), ← div_pow]
        congr 1; field_simp [hσ.ne']
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      calc (-1 : ℝ) ^ n / Real.pi *
            ((1 - 4 / σ) ^ n * (↑(n.choose k) * ((-(2 * (ux ^ 2 + up ^ 2) / (σ ^ 2 - 4 * σ))) ^ k / ↑k.factorial)))
          = (1 / (Real.pi * ↑k.factorial)) * ↑(n.choose k) *
              (((-1 : ℝ) ^ n * (1 - 4 / σ) ^ n) * (-(2 * (ux ^ 2 + up ^ 2) / (σ ^ 2 - 4 * σ))) ^ k) := by ring
        _ = (1 / (Real.pi * ↑k.factorial)) * ↑(n.choose k) *
              (((4 - σ) / σ) ^ (n - k) * (2 * (ux ^ 2 + up ^ 2) / σ ^ 2) ^ k) := by
              rw [hsign, hsplit_n, mul_assoc (((4 - σ) / σ) ^ (n - k)), hk_cancel]
        _ = (1 / (Real.pi * ↑k.factorial)) * ↑(n.choose k) *
              (((1 - σ / 4) ^ (n - k) * (σ / 4) ^ k / (σ / 4) ^ n) *
                (4 * (ux ^ 2 + up ^ 2) / σ ^ 2 / 2) ^ k) *
              (Real.exp ((ux ^ 2 + up ^ 2) / σ ^ 2) *
                Real.exp (-(4 * (ux ^ 2 + up ^ 2) / σ ^ 2) / 4)) := by
              rw [show 2 * (ux ^ 2 + up ^ 2) / σ ^ 2 = 4 * (ux ^ 2 + up ^ 2) / σ ^ 2 / 2 by ring,
                hnk_eq, hexp_c, mul_one]
        _ = _ := by ring
    calc (-1 : ℝ) ^ n / Real.pi *
          (√(2 * Real.pi / σ) * √(2 * Real.pi / σ) *
            Real.exp (ux ^ 2 / (2 * σ)) * Real.exp (up ^ 2 / (2 * σ)) *
            ((1 - 4 / σ) ^ n * ∑ k ∈ Finset.range (n + 1),
              ↑(n.choose k) * ((-(2 * (ux ^ 2 + up ^ 2) / (σ ^ 2 - 4 * σ))) ^ k / ↑k.factorial)))
        = (2 * Real.pi / σ) * Real.exp ((ux ^ 2 + up ^ 2) / (2 * σ)) *
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ n / Real.pi * ((1 - 4 / σ) ^ n *
                (↑(n.choose k) * ((-(2 * (ux ^ 2 + up ^ 2) / (σ ^ 2 - 4 * σ))) ^ k / ↑k.factorial))) := by
          have hpre : √(2 * Real.pi / σ) * √(2 * Real.pi / σ) *
              Real.exp (ux ^ 2 / (2 * σ)) * Real.exp (up ^ 2 / (2 * σ)) =
              (2 * Real.pi / σ) * Real.exp ((ux ^ 2 + up ^ 2) / (2 * σ)) := by
            rw [hsqrt_sq, mul_assoc, hexp_sum]
          rw [hpre, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (2 * Real.pi / σ) * Real.exp ((ux ^ 2 + up ^ 2) / (2 * σ)) *
            ∑ k ∈ Finset.range (n + 1),
              Real.exp ((ux ^ 2 + up ^ 2) / σ ^ 2) * (1 / (σ / 4) ^ n) *
                (↑(n.choose k) * (1 - σ / 4) ^ (n - k) * (σ / 4) ^ k *
                  fockHusimiQ k (ux / (σ / 2)) (up / (σ / 2))) := by
          congr 1; exact Finset.sum_congr rfl hstep_k
      _ = _ := by rw [← Finset.mul_sum]; ring
  · -- Part 4: Pure Fock collapse at p_det = 1 (σ = 4)
    intro n ux up
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
      have hne : n - k ≠ 0 := by omega
      simp [zero_pow hne]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-! ### Section 5: Confirmed Source Errata (Strictly Separated Supplemental Witnesses) -/

/-- **Confirmed Erratum `e001` (PDF p. 7, Sec. II, Eq. (7))**:
Eq. (7) prints the reconstructed covariance matrix in the orthogonalized $U$-basis as
$P\,\mathrm{cov}_{\hat{\rho}, U}\,P = [V \Sigma^+]^\mathsf{T} \mathrm{corr}\, V \Sigma^+ +
\frac{1}{2} U P U^\mathsf{T}$, which erroneously conjugates the vacuum projector by $U$
(mixing the original and orthogonalized bases). For the $2 \times 2$ vacuum state
$\mathrm{cov}_{\hat{\rho}} = \frac{1}{2} I_2$ ($\mathrm{corr} = 0$) with $45^\circ$ rotation $U$
and rank-1 projector $P = \mathrm{diag}(1, 0)$, the true LHS is $\mathrm{diag}(\frac{1}{2}, 0)$
whereas Eq. (7)'s RHS gives $\frac{1}{4}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \neq
\mathrm{diag}(\frac{1}{2}, 0)$. -/
public theorem erratum_e001_eq7_vacuum_projector_basis_mismatch :
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![1 / √2, -1 / √2; 1 / √2, 1 / √2]
    let Sm : Matrix (Fin 2) (Fin 2) ℝ := rectDiagMatrix (fun k => if k = 0 then 1 else 0)
    let Sp : Matrix (Fin 2) (Fin 2) ℝ := rectDiagPinv (fun k => if k = 0 then 1 else 0)
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ZLO := U * Sm * V.transpose
    let covρ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let corr := ZLO.transpose * covρ * ZLO - ZLO.transpose * ((1 / 2 : ℝ) • 1) * ZLO
    let P := Sm * Sp
    let covU := U.transpose * covρ * U
    U.transpose * U = 1 ∧
    corr = 0 ∧
    (P * covU * P) 0 0 = 1 / 2 ∧
    ((V * Sp).transpose * corr * (V * Sp) + (1 / 2 : ℝ) • (U * P * U.transpose)) 0 0 = 1 / 4 ∧
    P * covU * P ≠ (V * Sp).transpose * corr * (V * Sp) + (1 / 2 : ℝ) • (U * P * U.transpose) := by
  have hsq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have h2ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  set U : Matrix (Fin 2) (Fin 2) ℝ := !![1 / √2, -1 / √2; 1 / √2, 1 / √2]
  set Sm : Matrix (Fin 2) (Fin 2) ℝ := rectDiagMatrix (fun k => if k = 0 then 1 else 0)
  set Sp : Matrix (Fin 2) (Fin 2) ℝ := rectDiagPinv (fun k => if k = 0 then 1 else 0)
  set V : Matrix (Fin 2) (Fin 2) ℝ := 1
  set ZLO := U * Sm * V.transpose
  set covρ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  set corr := ZLO.transpose * covρ * ZLO - ZLO.transpose * ((1 / 2 : ℝ) • 1) * ZLO
  set P := Sm * Sp
  set covU := U.transpose * covρ * U
  have hU : U.transpose * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [h2ne]; linarith
    · ring
    · ring
    · field_simp [h2ne]; linarith
  have hcorr : corr = 0 := sub_self _
  have hP : P = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Sm, Sp, rectDiagMatrix, rectDiagPinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hcovU : covU = (1 / 2 : ℝ) • 1 := by
    simp only [covU, covρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  have hlhs00 : (P * covU * P) 0 0 = 1 / 2 := by
    rw [hP, hcovU]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hrhs00 : ((V * Sp).transpose * corr * (V * Sp) + (1 / 2 : ℝ) • (U * P * U.transpose)) 0 0 = 1 / 4 := by
    rw [hcorr, Matrix.mul_zero, Matrix.zero_mul, zero_add, hP]
    simp only [U, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      mul_zero, zero_mul, add_zero, mul_one]
    field_simp [h2ne]; linarith
  have hne : P * covU * P ≠ (V * Sp).transpose * corr * (V * Sp) + (1 / 2 : ℝ) • (U * P * U.transpose) := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    rw [hlhs00, hrhs00] at h0
    norm_num at h0
  exact ⟨hU, hcorr, hlhs00, hrhs00, hne⟩

/-- **Confirmed Erratum `e002` (PDF p. 3, Eq. (1))**:
Eq. (1) prints the multimode Gaussian Wigner function as
$W(\zeta) = \frac{1}{\sqrt{\det(\mathrm{cov})}} \exp(-\frac{1}{2}(\zeta - \mu)^\mathsf{T}\mathrm{cov}^{-1}(\zeta - \mu))$,
omitting the required $(2\pi)^{i_{\max}}$ phase-space normalization factor. Even for the
single-mode vacuum ($\mathrm{cov} = \frac{1}{2} I_2$, $\mu = 0$), Eq. (1) integrates over
$\mathbb{R}^2$ to $2\pi \neq 1$. -/
public theorem erratum_e002_eq1_wigner_missing_two_pi_normalization :
    (∫ z : ℝ × ℝ, (1 / √((1 / 2 : ℝ) * (1 / 2))) *
      Real.exp (-(1 / 2) * (2 * z.1 ^ 2 + 2 * z.2 ^ 2))) = 2 * Real.pi ∧
    (2 * Real.pi : ℝ) ≠ 1 := by
  have hdet : √((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  rw [hdet, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  have hfn : (fun z : ℝ × ℝ => (2 : ℝ) * Real.exp (-(1 / 2) * (2 * z.1 ^ 2 + 2 * z.2 ^ 2))) =
      fun z : ℝ × ℝ => 2 * (Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2)) := by
    ext ⟨x, p⟩; rw [← Real.exp_add]; congr 2; ring
  rw [hfn, MeasureTheory.integral_const_mul, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (fun x : ℝ => Real.exp (-1 * x ^ 2))
      (fun p : ℝ => Real.exp (-1 * p ^ 2)),
    integral_gaussian (1 : ℝ), div_one, Real.mul_self_sqrt Real.pi_pos.le]
  exact ⟨rfl, by linarith [Real.pi_gt_three]⟩

/-- **Confirmed Erratum `e003` (PDF p. 42, Supplementary Sec. XV, Eq. (162))**:
Eq. (162) rewrites the equal-singular-value ($\sigma_x = \sigma_p = \sigma$) Fock joint
probability distribution as a binomial mixture of Husimi $Q$-functions with extra exponential
factor $e^{(u_x^2 + u_p^2)/(4\sigma^2)}$ instead of the exact $e^{(u_x^2 + u_p^2)/\sigma^2}$
needed to cancel the Gaussian factor $\exp(-((u_x/(\sigma/2))^2 + (u_p/(\sigma/2))^2)/4) =
\exp(-(u_x^2 + u_p^2)/\sigma^2)$ inside $Q_k$. At $n = 0$, $\sigma = 2$, $u_x = 2$, $u_p = 0$,
the exact Eq. (160) value is $e$ whereas Eq. (162) evaluates to $e^{1/4} \neq e$. -/
public theorem erratum_e003_eq162_husimi_exponent_factor_four :
    let σ : ℝ := 2
    let ux : ℝ := 2
    let up : ℝ := 0
    let pdet := σ / 4
    let exactVal := (2 * Real.pi / σ) * Real.exp ((ux ^ 2 + up ^ 2) / (2 * σ)) *
      Real.exp ((ux ^ 2 + up ^ 2) / σ ^ 2) * (1 / pdet ^ 0) *
      fockHusimiQ 0 (ux / (σ / 2)) (up / (σ / 2))
    let printedEq162 := (2 * Real.pi / σ) * Real.exp ((ux ^ 2 + up ^ 2) / (2 * σ)) *
      Real.exp ((ux ^ 2 + up ^ 2) / (4 * σ ^ 2)) * (1 / pdet ^ 0) *
      fockHusimiQ 0 (ux / (σ / 2)) (up / (σ / 2))
    exactVal = Real.exp 1 ∧
    printedEq162 = Real.exp (1 / 4) ∧
    printedEq162 ≠ exactVal := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hex : (2 * Real.pi / 2) * Real.exp ((2 ^ 2 + 0 ^ 2) / (2 * 2)) *
      Real.exp ((2 ^ 2 + 0 ^ 2) / 2 ^ 2) * (1 / (2 / 4 : ℝ) ^ 0) *
      fockHusimiQ 0 (2 / (2 / 2)) (0 / (2 / 2)) = Real.exp 1 := by
    unfold fockHusimiQ
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, div_one]
    have hnorm : 2 * Real.pi / 2 * (1 / Real.pi) = 1 := by field_simp [hpi]
    have hexp : Real.exp ((2 ^ 2 + 0 ^ 2) / (2 * 2)) * Real.exp ((2 ^ 2 + 0 ^ 2) / 2 ^ 2) *
        Real.exp (-((2 / (2 / 2)) ^ 2 + (0 / (2 / 2)) ^ 2) / 4) = Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    calc 2 * Real.pi / 2 * Real.exp ((2 ^ 2 + 0 ^ 2) / (2 * 2)) *
          Real.exp ((2 ^ 2 + 0 ^ 2) / 2 ^ 2) * (1 / Real.pi *
            Real.exp (-((2 / (2 / 2)) ^ 2 + (0 / (2 / 2)) ^ 2) / 4))
        = (2 * Real.pi / 2 * (1 / Real.pi)) *
            (Real.exp ((2 ^ 2 + 0 ^ 2) / (2 * 2)) * Real.exp ((2 ^ 2 + 0 ^ 2) / 2 ^ 2) *
              Real.exp (-((2 / (2 / 2)) ^ 2 + (0 / (2 / 2)) ^ 2) / 4)) := by ring
      _ = Real.exp 1 := by rw [hnorm, hexp, one_mul]
  have hpr : (2 * Real.pi / 2) * Real.exp ((2 ^ 2 + 0 ^ 2) / (2 * 2)) *
      Real.exp ((2 ^ 2 + 0 ^ 2) / (4 * 2 ^ 2)) * (1 / (2 / 4 : ℝ) ^ 0) *
      fockHusimiQ 0 (2 / (2 / 2)) (0 / (2 / 2)) = Real.exp (1 / 4) := by
    unfold fockHusimiQ
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, div_one]
    have hnorm : 2 * Real.pi / 2 * (1 / Real.pi) = 1 := by field_simp [hpi]
    have hexp : Real.exp ((2 ^ 2 + 0 ^ 2) / (2 * 2)) * Real.exp ((2 ^ 2 + 0 ^ 2) / (4 * 2 ^ 2)) *
        Real.exp (-((2 / (2 / 2)) ^ 2 + (0 / (2 / 2)) ^ 2) / 4) = Real.exp (1 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    calc 2 * Real.pi / 2 * Real.exp ((2 ^ 2 + 0 ^ 2) / (2 * 2)) *
          Real.exp ((2 ^ 2 + 0 ^ 2) / (4 * 2 ^ 2)) * (1 / Real.pi *
            Real.exp (-((2 / (2 / 2)) ^ 2 + (0 / (2 / 2)) ^ 2) / 4))
        = (2 * Real.pi / 2 * (1 / Real.pi)) *
            (Real.exp ((2 ^ 2 + 0 ^ 2) / (2 * 2)) * Real.exp ((2 ^ 2 + 0 ^ 2) / (4 * 2 ^ 2)) *
              Real.exp (-((2 / (2 / 2)) ^ 2 + (0 / (2 / 2)) ^ 2) / 4)) := by ring
      _ = Real.exp (1 / 4) := by rw [hnorm, hexp, one_mul]
  refine ⟨hex, hpr, ?_⟩
  rw [hex, hpr]
  exact ne_of_lt (Real.exp_lt_exp.mpr (by norm_num))

end QatlibQuantumMeasurement.Papers.TimeCorrTomo25.CorrelationTomography
