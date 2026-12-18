module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Optimized Bosonic State Reconstruction via Excitation Counting (ORENS)

Formalization of Krisnanda, Fontaine, Copetudo, Song, Lee, Huang, Valadares, Liew, and Gao,
*Demonstrating efficient and robust bosonic state reconstruction via optimized excitation counting*,
arXiv:2403.03080v1 (2024).

## Contents
1. **Coherent Excitation-Number vs Ramsey Parity Mapping (`c001`)**:
   - Exact $2 \times 2$ driven qubit unitary evolution $U(t) = e^{-i(\Delta |e\rangle\langle e| + (\Omega/2)\sigma_y) t}$,
     its unitarity and Schrödinger ODE, and Rabi excitation probability Eq. (B1);
   - Cavity-qubit partial trace Eq. (B3)–(B6) & Eq. (3) with exact resonance peak $1$ and
     off-resonant selectivity crosstalk bound $\le 1/(1 + (\chi/\Omega)^2) \to 0$;
   - Ideal Ramsey $\pi/2$-wait-$\pi/2$ parity circuit Eq. (B7) ($p_e = (1 + P)/2$) and exact
     always-on dispersive-coupling Ramsey parity circuit Eqs. (B8)–(B12), deriving $f_1(\xi),
     f_2(\xi), f_3(\xi)$, normal parity $P'$, reversed-pulse parity $P'_{\mathrm{rev}}$, exact
     offset cancellation $P'_{\mathrm{cor}} = (P' - P'_{\mathrm{rev}})/2$, ideal limit
     $\xi = 0$, and high-Fock degradation limit $(f_1, f_2, f_3) \to (0, 0, 1)$ ($P' \to -1$).
2. **Pure-Dephasing Lindblad Dynamics (`c002`)**:
   - Exact Lindblad master equation Eq. (C3) reduced to the damped Bloch oscillator ODE;
   - Exact closed-form solution $w_{\mathrm{exact}}(\gamma)$ of Eq. (C4) verified against the
     Lindblad ODE across all three damping regimes ($\gamma < 1$, $\gamma = 1$, $\gamma > 1$);
   - Exact small-dephasing second-order Taylor validity of Eq. (5)/(C5)
     ($w_{\mathrm{exact}}(\gamma) = \frac{1}{2}(1 + e^{-\gamma\pi}) + O(\gamma^3)$ as
     $\gamma \to 0^+$) and ideal-model lower bound $w_{\mathrm{approx}} > 1/2$;
   - Exact wait-time dephasing decay $P' = P e^{-t_w/T_\phi} \to 0$ for parity Eq. (6)/(C6).
3. **Qubit Residual Thermal Population (`c003`)**:
   - Exact scaling-and-offset formula $p'_n = (1 - 2\lambda) p_n + \lambda$ (Eqs. (C7)–(C9)) and
     pure-scaling parity formula $P' = (1 - 2\lambda) P$ (Eqs. (C10)–(C11)) with exact inverses.
4. **Truncated Linear Inversion, Condition Number, and Measurement Overhead (`c004`)**:
   - Minimal observable count $N^*_{\mathrm{obs}} = D^2 - 1$, affine trace-1 reduction
     $W \vec{Y} + V = \vec{p}$, condition-number relative error bound with optimal $\kappa(W) = 1$,
     and exact $2\times$ measurement reduction of ORENS ($N^*_{\mathrm{obs}}$) vs corrected Wigner
     ($2 N^*_{\mathrm{obs}}$).
5. **Confirmed Source Errata (`e001`–`e003`, strictly separated from claim proofs)**:
   - `e001`: Refutation of Eq. (5)'s global $1/2$ contrast floor by the exact Lindblad solution
     Eq. (C4) ($w_{\mathrm{exact}}(1) < 1/2$, $w_{\mathrm{exact}}(5/\pi) < 0.35 < 1/2$, and
     Quantum Zeno decay $w_{\mathrm{exact}}(\gamma) \to 0$ as $\gamma \to +\infty$);
   - `e002`: Refutation of Eq. (D4)'s claim that $(D^2 - 1) \times D^2$ matrix $M$ has invertible
     Gram matrix $M^\dagger M$ ($\det(M^\dagger M) = 0$ for every $D \ge 1$);
   - `e003`: Non-unitarity of Eq. (1)'s printed displacement operator
     $\hat{D}(\alpha) = e^{\alpha \hat{a}^\dagger + \alpha^* \hat{a}}$ (wrong `+` sign) and
     non-Hermitian eigenvalue $e^i \neq -1$ of Eq. (B7)'s printed $\hat{P} = e^{i \hat{a}^\dagger \hat{a}}$
     (missing $\pi$).
-/

namespace QatlibQuantumMeasurement.Papers.OrensBoson24.ExcitationCounting

open Complex Matrix Real Filter Topology

/-! ### Section 1: Qubit Operators and Exact Coherent Dynamics (`c001`) -/

/-- Pauli $\sigma_y$ matrix in the computational basis $\{|g\rangle, |e\rangle\}$. -/
public def sigmaY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Pauli $\sigma_z$ matrix in the computational basis $\{|g\rangle, |e\rangle\}$,
with $|g\rangle = (1, 0)^T$ ($+1$ eigenstate) and $|e\rangle = (0, 1)^T$ ($-1$ eigenstate). -/
public def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Pauli $\sigma_x$ matrix in the computational basis $\{|g\rangle, |e\rangle\}$. -/
public def sigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Excited-state projector $|e\rangle\langle e|$ on the ancillary qubit. -/
public def projE : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; 0, 1]

/-- Driven qubit Hamiltonian $\hat{H}(\Delta, \Omega) = \Delta |e\rangle\langle e| + (\Omega/2)\sigma_y$
from Eq. (2) and Appendix B.1 (setting $\hbar = 1$). -/
public noncomputable def drivenQubitHam (Δ Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Δ : ℂ) • projE + ((Ω / 2 : ℝ) : ℂ) • sigmaY

/-- Exact $2 \times 2$ unitary time-evolution operator $U(\Delta, \Omega, t) = \exp(-i \hat{H}(\Delta, \Omega) t)$
for the driven qubit Hamiltonian $\hat{H}(\Delta, \Omega) = \Delta |e\rangle\langle e| + (\Omega/2)\sigma_y$. -/
public noncomputable def rabiUnitary (Δ Ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ω := √(Ω ^ 2 + Δ ^ 2)
  let ph := Complex.exp (-Complex.I * ((Δ * t / 2 : ℝ) : ℂ))
  if ω = 0 then 1
  else
    let c : ℂ := ((Real.cos (ω * t / 2) : ℝ) : ℂ)
    let s : ℂ := ((Real.sin (ω * t / 2) : ℝ) : ℂ)
    let a : ℂ := ((Δ / ω : ℝ) : ℂ)
    let b : ℂ := ((Ω / ω : ℝ) : ℂ)
    ph • !![c + Complex.I * s * a, -s * b; s * b, c - Complex.I * s * a]

private lemma rabi_ab_sq {Δ Ω : ℝ} (hω : √(Ω ^ 2 + Δ ^ 2) ≠ 0) :
    (Δ / √(Ω ^ 2 + Δ ^ 2)) ^ 2 + (Ω / √(Ω ^ 2 + Δ ^ 2)) ^ 2 = 1 := by
  have hpos : 0 < Ω ^ 2 + Δ ^ 2 := by
    have hnn : 0 ≤ Ω ^ 2 + Δ ^ 2 := by positivity
    rcases eq_or_lt_of_le hnn with h0 | hlt
    · exfalso; apply hω; rw [← h0, Real.sqrt_zero]
    · exact hlt
  have hsq : √(Ω ^ 2 + Δ ^ 2) ^ 2 = Ω ^ 2 + Δ ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hω]
  rw [hsq]
  ring

private lemma phase_conj_mul (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [← Complex.exp_add]
  have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma rabiUnitary_unitary (Δ Ω t : ℝ) :
    (rabiUnitary Δ Ω t).conjTranspose * rabiUnitary Δ Ω t = 1 := by
  unfold rabiUnitary
  dsimp only
  set ω := √(Ω ^ 2 + Δ ^ 2)
  split_ifs with hω
  · simp
  · have hab : (Δ / ω) ^ 2 + (Ω / ω) ^ 2 = 1 := rabi_ab_sq hω
    have hcs : Real.cos (ω * t / 2) ^ 2 + Real.sin (ω * t / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hph := phase_conj_mul (Δ * t / 2)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Complex.star_def, map_mul, map_add, map_sub, map_neg, Complex.conj_I,
        Complex.conj_ofReal, ite_true, ite_false, Fin.reduceEq]
    · calc
        (starRingEnd ℂ) (Complex.exp (-Complex.I * ↑(Δ * t / 2))) *
              (↑(Real.cos (ω * t / 2)) + -Complex.I * ↑(Real.sin (ω * t / 2)) * ↑(Δ / ω)) *
            (Complex.exp (-Complex.I * ↑(Δ * t / 2)) *
              (↑(Real.cos (ω * t / 2)) + Complex.I * ↑(Real.sin (ω * t / 2)) * ↑(Δ / ω))) +
          (starRingEnd ℂ) (Complex.exp (-Complex.I * ↑(Δ * t / 2))) *
              (↑(Real.sin (ω * t / 2)) * ↑(Ω / ω)) *
            (Complex.exp (-Complex.I * ↑(Δ * t / 2)) *
              (↑(Real.sin (ω * t / 2)) * ↑(Ω / ω)))
          = ((starRingEnd ℂ) (Complex.exp (-Complex.I * ↑(Δ * t / 2))) *
              Complex.exp (-Complex.I * ↑(Δ * t / 2))) *
            (↑(Real.cos (ω * t / 2) ^ 2 +
              Real.sin (ω * t / 2) ^ 2 * ((Δ / ω) ^ 2 + (Ω / ω) ^ 2))) := by
              push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = 1 := by
              rw [← Complex.star_def, hph, hab, mul_one, hcs, one_mul]; norm_num
    · ring
    · ring
    · calc
        (starRingEnd ℂ) (Complex.exp (-Complex.I * ↑(Δ * t / 2))) *
              (-↑(Real.sin (ω * t / 2)) * ↑(Ω / ω)) *
            (Complex.exp (-Complex.I * ↑(Δ * t / 2)) *
              (-↑(Real.sin (ω * t / 2)) * ↑(Ω / ω))) +
          (starRingEnd ℂ) (Complex.exp (-Complex.I * ↑(Δ * t / 2))) *
              (↑(Real.cos (ω * t / 2)) - -Complex.I * ↑(Real.sin (ω * t / 2)) * ↑(Δ / ω)) *
            (Complex.exp (-Complex.I * ↑(Δ * t / 2)) *
              (↑(Real.cos (ω * t / 2)) - Complex.I * ↑(Real.sin (ω * t / 2)) * ↑(Δ / ω)))
          = ((starRingEnd ℂ) (Complex.exp (-Complex.I * ↑(Δ * t / 2))) *
              Complex.exp (-Complex.I * ↑(Δ * t / 2))) *
            (↑(Real.cos (ω * t / 2) ^ 2 +
              Real.sin (ω * t / 2) ^ 2 * ((Δ / ω) ^ 2 + (Ω / ω) ^ 2))) := by
              push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = 1 := by
              rw [← Complex.star_def, hph, hab, mul_one, hcs, one_mul]; norm_num

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => (f s : ℂ)) (f' : ℂ) t :=
  hf.ofReal_comp

private lemma rabiUnitary_schrodinger (Δ Ω t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => rabiUnitary Δ Ω s i j)
      ((-Complex.I • (drivenQubitHam Δ Ω * rabiUnitary Δ Ω t)) i j) t := by
  unfold rabiUnitary
  dsimp only
  set ω := √(Ω ^ 2 + Δ ^ 2) with hω_def
  by_cases hω : ω = 0
  · have hsum : Ω ^ 2 + Δ ^ 2 = 0 := by
      have h0 : ω ^ 2 = 0 := by rw [hω]; norm_num
      rwa [hω_def, Real.sq_sqrt (by positivity)] at h0
    have hΩ : Ω = 0 := by nlinarith
    have hΔ : Δ = 0 := by nlinarith
    simp only [hω, ite_true, drivenQubitHam, hΔ, hΩ, zero_div, Complex.ofReal_zero,
      zero_smul, add_zero, Matrix.zero_mul, smul_zero, Matrix.zero_apply]
    exact hasDerivAt_const t _
  · simp only [hω, ite_false]
    have hpos : 0 < Ω ^ 2 + Δ ^ 2 := by
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ Ω ^ 2 + Δ ^ 2 by positivity) with h0 | hlt
      · exfalso; apply hω; rw [hω_def, ← h0, Real.sqrt_zero]
      · exact hlt
    have hω_sq : ω ^ 2 = Ω ^ 2 + Δ ^ 2 := by rw [hω_def]; exact Real.sq_sqrt hpos.le
    have hph : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * ((Δ * s / 2 : ℝ) : ℂ)))
        (Complex.exp (-Complex.I * ((Δ * t / 2 : ℝ) : ℂ)) *
          (-Complex.I * ((Δ / 2 : ℝ) : ℂ))) t := by
      have h1 : HasDerivAt (fun s : ℝ => Δ * s / 2) (Δ / 2) t := by
        simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul Δ).div_const 2
      have h2 : HasDerivAt (fun s : ℝ => -Complex.I * ((Δ * s / 2 : ℝ) : ℂ))
          (-Complex.I * ((Δ / 2 : ℝ) : ℂ)) t :=
        (hasDerivAt_ofReal_comp h1).const_mul (-Complex.I)
      simpa using h2.cexp
    have hcos : HasDerivAt (fun s : ℝ => ((Real.cos (ω * s / 2) : ℝ) : ℂ))
        (((-Real.sin (ω * t / 2) * (ω / 2) : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => ω * s / 2) (ω / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).div_const 2
      exact hasDerivAt_ofReal_comp (h1.cos)
    have hsin : HasDerivAt (fun s : ℝ => ((Real.sin (ω * s / 2) : ℝ) : ℂ))
        (((Real.cos (ω * t / 2) * (ω / 2) : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => ω * s / 2) (ω / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).div_const 2
      exact hasDerivAt_ofReal_comp (h1.sin)
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hsqc : (ω : ℂ) ^ 2 = (Ω : ℂ) ^ 2 + (Δ : ℂ) ^ 2 := by exact_mod_cast hω_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.mk_zero, Fin.mk_one, smul_eq_mul,
        drivenQubitHam, projE, sigmaY, Matrix.add_apply]
    · have hinner : HasDerivAt
          (fun s : ℝ => ((Real.cos (ω * s / 2) : ℝ) : ℂ) +
            Complex.I * ((Real.sin (ω * s / 2) : ℝ) : ℂ) * ((Δ / ω : ℝ) : ℂ))
          (((-Real.sin (ω * t / 2) * (ω / 2) : ℝ) : ℂ) +
            Complex.I * ((Real.cos (ω * t / 2) * (ω / 2) : ℝ) : ℂ) * ((Δ / ω : ℝ) : ℂ)) t :=
        hcos.add ((hsin.const_mul Complex.I).mul_const ((Δ / ω : ℝ) : ℂ))
      have hd := hph.mul hinner
      refine hd.congr_deriv ?_
      push_cast; field_simp [hωc]; ring_nf; rw [hsqc, Complex.I_sq]; ring
    · have hinner : HasDerivAt
          (fun s : ℝ => -((Real.sin (ω * s / 2) : ℝ) : ℂ) * ((Ω / ω : ℝ) : ℂ))
          (-((Real.cos (ω * t / 2) * (ω / 2) : ℝ) : ℂ) * ((Ω / ω : ℝ) : ℂ)) t :=
        hsin.neg.mul_const ((Ω / ω : ℝ) : ℂ)
      have hd := hph.mul hinner
      refine hd.congr_deriv ?_
      push_cast; field_simp [hωc]; ring_nf; rw [hI3, Complex.I_sq]; ring
    · have hinner : HasDerivAt
          (fun s : ℝ => ((Real.sin (ω * s / 2) : ℝ) : ℂ) * ((Ω / ω : ℝ) : ℂ))
          (((Real.cos (ω * t / 2) * (ω / 2) : ℝ) : ℂ) * ((Ω / ω : ℝ) : ℂ)) t :=
        hsin.mul_const ((Ω / ω : ℝ) : ℂ)
      have hd := hph.mul hinner
      refine hd.congr_deriv ?_
      push_cast; field_simp [hωc]; ring_nf; rw [hI3, Complex.I_sq]; ring
    · have hinner : HasDerivAt
          (fun s : ℝ => ((Real.cos (ω * s / 2) : ℝ) : ℂ) -
            Complex.I * ((Real.sin (ω * s / 2) : ℝ) : ℂ) * ((Δ / ω : ℝ) : ℂ))
          (((-Real.sin (ω * t / 2) * (ω / 2) : ℝ) : ℂ) -
            Complex.I * ((Real.cos (ω * t / 2) * (ω / 2) : ℝ) : ℂ) * ((Δ / ω : ℝ) : ℂ)) t :=
        hcos.sub ((hsin.const_mul Complex.I).mul_const ((Δ / ω : ℝ) : ℂ))
      have hd := hph.mul hinner
      refine hd.congr_deriv ?_
      push_cast; field_simp [hωc]; ring_nf; rw [hsqc, Complex.I_sq]; ring

/-- Selective excitation-number weight function $w_{\mathrm{sel}}(\eta) = \frac{1}{1+\eta^2}\sin^2(\frac{\pi}{2}\sqrt{1+\eta^2})$
from Appendix B.1 Eq. (B6), where $\eta = (\Delta - \chi n)/\Omega$. -/
public noncomputable def selectivityWeight (η : ℝ) : ℝ :=
  (1 / (1 + η ^ 2)) * Real.sin (Real.pi / 2 * √(1 + η ^ 2)) ^ 2

/-- **Claim `c001` (Part 1 — Excitation-Number Rabi Dynamics & Selectivity, Eqs. (3), (B1)–(B6))**:
1. The driven-qubit propagator `rabiUnitary Δ Ω t` is unitary, starts at $I$, and solves the
   exact Schrödinger ODE $\frac{d}{dt} U(t) = -i (\Delta |e\rangle\langle e| + \frac{\Omega}{2}\sigma_y) U(t)$.
2. Starting from $|g\rangle$, the excited-state probability at time $t$ equals Eq. (B1):
   $p_e(t) = |U(t)_{e,g}|^2 = \frac{\Omega^2}{\Omega^2 + \Delta^2} \sin^2\!\left(\frac{t}{2}\sqrt{\Omega^2 + \Delta^2}\right)$.
3. At the selective $\pi$-pulse time $t_{\mathrm{sel}} = \pi/\Omega$ ($\Omega > 0$), for any Fock
   distribution $p : \mathrm{Fin}\,D \to \mathbb{R}$ ($p_n \ge 0$, $\sum_n p_n = 1$), the cavity-qubit
   partial trace yields Eq. (B4)/(B6) $p_e(t_{\mathrm{sel}}) = \sum_n p_n w_{\mathrm{sel}}((\Delta - \chi n)/\Omega)$.
4. At resonance $\Delta = \chi n_0$, the target weight is exact ($w_{\mathrm{sel}}(0) = 1$), every
   off-resonant weight satisfies $0 \le w_{\mathrm{sel}}(\eta) \le (1 + \eta^2)^{-1}$, so the
   selectivity error is bounded by $|p_e(\chi n_0) - p_{n_0}| \le \frac{1 - p_{n_0}}{1 + (\chi/\Omega)^2}$,
   which vanishes as $\chi/\Omega \to \infty$ (Eq. (B5) / Eq. (3)). -/
public theorem excitation_number_rabi_and_selectivity_eq3_eqB1_eqB6 :
    (∀ Δ Ω t : ℝ,
      (rabiUnitary Δ Ω t).conjTranspose * rabiUnitary Δ Ω t = 1 ∧
      rabiUnitary Δ Ω 0 = 1 ∧
      ∀ i j : Fin 2,
        HasDerivAt (fun s => rabiUnitary Δ Ω s i j)
          ((-Complex.I • (drivenQubitHam Δ Ω * rabiUnitary Δ Ω t)) i j) t) ∧
    (∀ Δ Ω t : ℝ, Ω ≠ 0 →
      ‖rabiUnitary Δ Ω t 1 0‖ ^ 2 =
        Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * Real.sin (√(Ω ^ 2 + Δ ^ 2) * t / 2) ^ 2) ∧
    (∀ {D : ℕ} (p : Fin D → ℝ) (Δ χ Ω : ℝ), 0 < Ω →
      ∑ n : Fin D, p n * ‖rabiUnitary (Δ - χ * n) Ω (Real.pi / Ω) 1 0‖ ^ 2 =
        ∑ n : Fin D, p n * selectivityWeight ((Δ - χ * n) / Ω)) ∧
    (selectivityWeight 0 = 1 ∧
      ∀ η : ℝ, 0 ≤ selectivityWeight η ∧ selectivityWeight η ≤ 1 / (1 + η ^ 2)) ∧
    (∀ {D : ℕ} (p : Fin D → ℝ) (n₀ : Fin D) (χ Ω : ℝ),
      0 < Ω → 0 < χ → (∀ n, 0 ≤ p n) → ∑ n, p n = 1 →
      0 ≤ (∑ n : Fin D, p n * selectivityWeight ((χ * n₀ - χ * n) / Ω)) - p n₀ ∧
      (∑ n : Fin D, p n * selectivityWeight ((χ * n₀ - χ * n) / Ω)) - p n₀ ≤
        (1 - p n₀) / (1 + (χ / Ω) ^ 2)) ∧
    (∀ c : ℝ, Tendsto (fun r : ℝ => c / (1 + r ^ 2)) atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ Ω t
    refine ⟨rabiUnitary_unitary Δ Ω t, ?_, rabiUnitary_schrodinger Δ Ω t⟩
    unfold rabiUnitary
    dsimp only
    split_ifs
    · rfl
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro Δ Ω t hΩ
    have hpos : 0 < Ω ^ 2 + Δ ^ 2 := by positivity
    have hω : √(Ω ^ 2 + Δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    unfold rabiUnitary
    simp only [hω, ite_false, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, norm_mul]
    have hnorm_ph : ‖Complex.exp (-Complex.I * ((Δ * t / 2 : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((Δ * t / 2 : ℝ) : ℂ) = ((-(Δ * t / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm_ph, one_mul, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow, Real.sq_sqrt hpos.le]
    ring
  · intro D p Δ χ Ω hΩ
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hpos : 0 < Ω ^ 2 + (Δ - χ * ↑n) ^ 2 := by positivity
    have hω : √(Ω ^ 2 + (Δ - χ * ↑n) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    unfold rabiUnitary selectivityWeight
    simp only [hω, ite_false, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, norm_mul]
    have hnorm_ph : ‖Complex.exp (-Complex.I * (((Δ - χ * ↑n) * (Real.pi / Ω) / 2 : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * (((Δ - χ * ↑n) * (Real.pi / Ω) / 2 : ℝ) : ℂ) =
          ((-((Δ - χ * ↑n) * (Real.pi / Ω) / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm_ph, one_mul, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow, Real.sq_sqrt hpos.le]
    have hratio : Ω ^ 2 / (Ω ^ 2 + (Δ - χ * ↑n) ^ 2) = 1 / (1 + ((Δ - χ * ↑n) / Ω) ^ 2) := by
      field_simp [hΩ.ne']
    have harg : √(Ω ^ 2 + (Δ - χ * ↑n) ^ 2) * (Real.pi / Ω) / 2 =
        Real.pi / 2 * √(1 + ((Δ - χ * ↑n) / Ω) ^ 2) := by
      have hfactor : Ω ^ 2 + (Δ - χ * ↑n) ^ 2 = Ω ^ 2 * (1 + ((Δ - χ * ↑n) / Ω) ^ 2) := by
        field_simp [hΩ.ne']
      rw [hfactor, Real.sqrt_mul (sq_nonneg Ω), Real.sqrt_sq hΩ.le]
      field_simp [hΩ.ne']
    rw [harg, ← hratio]; ring
  · refine ⟨?_, fun η => ⟨?_, ?_⟩⟩
    · unfold selectivityWeight; simp [Real.sin_pi_div_two]
    · unfold selectivityWeight; positivity
    · unfold selectivityWeight
      have hsin : Real.sin (Real.pi / 2 * √(1 + η ^ 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith [show (0 : ℝ) ≤ 1 / (1 + η ^ 2) by positivity]
  · intro D p n₀ χ Ω hΩ hχ hp hsum
    have hsplit : ∑ n : Fin D, p n * selectivityWeight ((χ * ↑n₀ - χ * ↑n) / Ω) =
        p n₀ + ∑ n ∈ Finset.univ.erase n₀, p n * selectivityWeight ((χ * ↑n₀ - χ * ↑n) / Ω) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)]
      have h0 : (χ * (n₀ : ℝ) - χ * (n₀ : ℝ)) / Ω = 0 := by ring
      rw [h0, show selectivityWeight 0 = 1 by unfold selectivityWeight; simp [Real.sin_pi_div_two],
        mul_one]
    rw [hsplit, add_sub_cancel_left]
    constructor
    · exact Finset.sum_nonneg fun n _ => mul_nonneg (hp n) (by unfold selectivityWeight; positivity)
    · have hle : ∑ n ∈ Finset.univ.erase n₀, p n * selectivityWeight ((χ * ↑n₀ - χ * ↑n) / Ω) ≤
          ∑ n ∈ Finset.univ.erase n₀, p n * (1 / (1 + (χ / Ω) ^ 2)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hne : (n : ℕ) ≠ (n₀ : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hn)
        have hdiff_ge : (1 : ℝ) ≤ |(n₀ : ℝ) - (n : ℝ)| := by
          have hne_z : (n₀ : ℤ) - (n : ℤ) ≠ 0 := by omega
          have h1z : (1 : ℤ) ≤ |(n₀ : ℤ) - (n : ℤ)| := Int.one_le_abs hne_z
          exact_mod_cast h1z
        have hη_sq : (χ / Ω) ^ 2 ≤ ((χ * ↑n₀ - χ * ↑n) / Ω) ^ 2 := by
          have hrew : (χ * (n₀ : ℝ) - χ * (n : ℝ)) / Ω = (χ / Ω) * ((n₀ : ℝ) - (n : ℝ)) := by ring
          rw [hrew, mul_pow]
          have hsq1 : (1 : ℝ) ≤ ((n₀ : ℝ) - (n : ℝ)) ^ 2 := by
            nlinarith [sq_abs ((n₀ : ℝ) - (n : ℝ))]
          nlinarith [sq_nonneg (χ / Ω)]
        have hw1 : selectivityWeight ((χ * ↑n₀ - χ * ↑n) / Ω) ≤
            1 / (1 + ((χ * ↑n₀ - χ * ↑n) / Ω) ^ 2) := by
          unfold selectivityWeight
          nlinarith [Real.sin_sq_le_one (Real.pi / 2 * √(1 + ((χ * ↑n₀ - χ * ↑n) / Ω) ^ 2)),
            show (0 : ℝ) ≤ 1 / (1 + ((χ * ↑n₀ - χ * ↑n) / Ω) ^ 2) by positivity]
        have hw2 : 1 / (1 + ((χ * ↑n₀ - χ * ↑n) / Ω) ^ 2) ≤ 1 / (1 + (χ / Ω) ^ 2) := by
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_left (hw1.trans hw2) (hp n)
      have hrest : ∑ n ∈ Finset.univ.erase n₀, p n = 1 - p n₀ := by
        have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ n₀)
        linarith
      calc ∑ n ∈ Finset.univ.erase n₀, p n * selectivityWeight ((χ * ↑n₀ - χ * ↑n) / Ω)
          ≤ ∑ n ∈ Finset.univ.erase n₀, p n * (1 / (1 + (χ / Ω) ^ 2)) := hle
        _ = (∑ n ∈ Finset.univ.erase n₀, p n) * (1 / (1 + (χ / Ω) ^ 2)) := by
            rw [← Finset.sum_mul]
        _ = (1 - p n₀) / (1 + (χ / Ω) ^ 2) := by rw [hrest]; ring
  · intro c
    have hden : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp hden)

/-- Dispersive-error parity coefficient $f_1(\xi)$ from Appendix B.2 Eq. (B9). -/
public noncomputable def parityF1 (ξ : ℝ) : ℝ :=
  (Real.sin (Real.pi / 2 * √(1 + ξ ^ 2)) ^ 2 +
    2 * ξ ^ 2 * Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)) *
      (1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)))) / (1 + ξ ^ 2) ^ 2

/-- Dispersive-error parity coefficient $f_2(\xi)$ from Appendix B.2 Eq. (B9). -/
public noncomputable def parityF2 (ξ : ℝ) : ℝ :=
  (2 * ξ / (1 + ξ ^ 2) ^ (3 / 2 : ℝ)) * Real.sin (Real.pi / 2 * √(1 + ξ ^ 2)) *
    (1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)))

/-- Dispersive-error parity offset coefficient $f_3(\xi)$ from Appendix B.2 Eq. (B9). -/
public noncomputable def parityF3 (ξ : ℝ) : ℝ :=
  (ξ ^ 2 + Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))) ^ 2 / (1 + ξ ^ 2) ^ 2

/-- Dispersive wait-time phase gate $\mathrm{diag}(1, e^{i \theta_w})$ acting on the ancillary qubit
during the wait interval $t_w$ when the cavity is in Fock state $|n\rangle$ ($\theta_w = \chi n t_w$). -/
public noncomputable def parityWaitUnitary (θw : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp (Complex.I * (θw : ℂ))]

/-- Final qubit state after the Ramsey parity sequence $U_2 U_w U_1 |g\rangle$ with always-on
dispersive ratio $\xi = \chi n / \Omega$, wait phase $\theta_w = \chi n t_w$, and second-pulse
sign $s_2 \in \{+1, -1\}$ ($+1$ for normal parity Eq. (B8), $-1$ for reversed parity Eq. (B11)). -/
public noncomputable def ramseyParityState (s₂ ξ θw : ℝ) : Fin 2 → ℂ :=
  (rabiUnitary (-ξ) s₂ (Real.pi / 2) * parityWaitUnitary θw *
    rabiUnitary (-ξ) 1 (Real.pi / 2)).mulVec ![1, 0]

private lemma ramsey_parity_z_expectation (s₂ ξ θw : ℝ) (hs : s₂ = 1 ∨ s₂ = -1) :
    ‖ramseyParityState s₂ ξ θw 1‖ ^ 2 - ‖ramseyParityState s₂ ξ θw 0‖ ^ 2 =
      s₂ * parityF1 ξ * Real.cos θw - s₂ * parityF2 ξ * Real.sin θw - parityF3 ξ := by
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  set R := √(1 + ξ ^ 2)
  have hRpos : 0 < R := Real.sqrt_pos.mpr hpos
  have hRne : R ≠ 0 := hRpos.ne'
  have hRsq : R ^ 2 = 1 + ξ ^ 2 := Real.sq_sqrt hpos.le
  have hs2 : s₂ ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hR1 : √((1 : ℝ) ^ 2 + (-ξ) ^ 2) = R := by
    show √((1 : ℝ) ^ 2 + (-ξ) ^ 2) = √(1 + ξ ^ 2); congr 1; ring
  have hRs : √(s₂ ^ 2 + (-ξ) ^ 2) = R := by
    rw [hs2]; show √(1 + (-ξ) ^ 2) = √(1 + ξ ^ 2); congr 1; ring
  have hR32 : (1 + ξ ^ 2) ^ (3 / 2 : ℝ) = (1 + ξ ^ 2) * R := by
    have h32 : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [h32, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  set θ := R * (Real.pi / 2) / 2
  have h2θ : Real.pi / 2 * R = 2 * θ := by simp only [θ]; ring
  set c := Real.cos θ
  set s := Real.sin θ
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos2 : Real.cos (Real.pi / 2 * R) = 2 * c ^ 2 - 1 := by
    rw [h2θ, Real.cos_two_mul]
  have hsin2 : Real.sin (Real.pi / 2 * R) = 2 * s * c := by
    rw [h2θ, Real.sin_two_mul]
  have h1mcos2 : 1 - Real.cos (Real.pi / 2 * R) = 2 * s ^ 2 := by
    rw [hcos2]; linarith
  -- Expand the state vector components
  have hψ : ramseyParityState s₂ ξ θw 0 =
        Complex.exp (-Complex.I * ((-ξ * (Real.pi / 2) / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((-ξ * (Real.pi / 2) / 2 : ℝ) : ℂ)) *
        ((↑c - Complex.I * ↑s * ↑(ξ / R)) * (↑c - Complex.I * ↑s * ↑(ξ / R)) -
          Complex.exp (Complex.I * ↑θw) * (↑s * ↑(s₂ / R)) * (↑s * ↑(1 / R))) ∧
      ramseyParityState s₂ ξ θw 1 =
        Complex.exp (-Complex.I * ((-ξ * (Real.pi / 2) / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((-ξ * (Real.pi / 2) / 2 : ℝ) : ℂ)) *
        ((↑s * ↑(s₂ / R)) * (↑c - Complex.I * ↑s * ↑(ξ / R)) +
          Complex.exp (Complex.I * ↑θw) * (↑c + Complex.I * ↑s * ↑(ξ / R)) * (↑s * ↑(1 / R))) := by
    unfold ramseyParityState rabiUnitary parityWaitUnitary
    dsimp only
    rw [hR1, hRs]
    simp only [hRne, ite_false, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, neg_div]
    rw [show Real.cos (R * (Real.pi / 2) / 2) = c from rfl,
      show Real.sin (R * (Real.pi / 2) / 2) = s from rfl]
    constructor <;> push_cast <;> ring
  -- Phase factor has norm 1
  have hph1 : ‖Complex.exp (-Complex.I * ((-ξ * (Real.pi / 2) / 2 : ℝ) : ℂ))‖ = 1 := by
    have : -Complex.I * ((-ξ * (Real.pi / 2) / 2 : ℝ) : ℂ) =
        ((-(-ξ * (Real.pi / 2) / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hexp_w : Complex.exp (Complex.I * (θw : ℂ)) =
      (Real.cos θw : ℂ) + (Real.sin θw : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm0 : ‖ramseyParityState s₂ ξ θw 0‖ ^ 2 =
      ((c ^ 2 - s ^ 2 * (ξ / R) ^ 2 - Real.cos θw * s ^ 2 * s₂ / R ^ 2) ^ 2 +
       (-2 * c * s * (ξ / R) - Real.sin θw * s ^ 2 * s₂ / R ^ 2) ^ 2) := by
    rw [hψ.1, norm_mul, norm_mul, hph1, one_mul, one_mul, Complex.sq_norm, Complex.normSq_apply]
    have hre : (((↑c - Complex.I * ↑s * ↑(ξ / R)) * (↑c - Complex.I * ↑s * ↑(ξ / R)) -
        Complex.exp (Complex.I * ↑θw) * (↑s * ↑(s₂ / R)) * (↑s * ↑(1 / R))) : ℂ).re =
        c ^ 2 - s ^ 2 * (ξ / R) ^ 2 - Real.cos θw * s ^ 2 * s₂ / R ^ 2 := by
      rw [hexp_w]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hRne]; ring
    have him : (((↑c - Complex.I * ↑s * ↑(ξ / R)) * (↑c - Complex.I * ↑s * ↑(ξ / R)) -
        Complex.exp (Complex.I * ↑θw) * (↑s * ↑(s₂ / R)) * (↑s * ↑(1 / R))) : ℂ).im =
        -2 * c * s * (ξ / R) - Real.sin θw * s ^ 2 * s₂ / R ^ 2 := by
      rw [hexp_w]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hRne]; ring
    rw [hre, him]; ring
  have hnorm1 : ‖ramseyParityState s₂ ξ θw 1‖ ^ 2 =
      ((s * (s₂ / R) * c + (Real.cos θw * c - Real.sin θw * s * (ξ / R)) * (s / R)) ^ 2 +
       (-s * (s₂ / R) * s * (ξ / R) + (Real.sin θw * c + Real.cos θw * s * (ξ / R)) * (s / R)) ^ 2) := by
    rw [hψ.2, norm_mul, norm_mul, hph1, one_mul, one_mul, Complex.sq_norm, Complex.normSq_apply]
    have hre : (((↑s * ↑(s₂ / R)) * (↑c - Complex.I * ↑s * ↑(ξ / R)) +
        Complex.exp (Complex.I * ↑θw) * (↑c + Complex.I * ↑s * ↑(ξ / R)) * (↑s * ↑(1 / R))) : ℂ).re =
        s * (s₂ / R) * c + (Real.cos θw * c - Real.sin θw * s * (ξ / R)) * (s / R) := by
      rw [hexp_w]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hRne]; ring
    have him : (((↑s * ↑(s₂ / R)) * (↑c - Complex.I * ↑s * ↑(ξ / R)) +
        Complex.exp (Complex.I * ↑θw) * (↑c + Complex.I * ↑s * ↑(ξ / R)) * (↑s * ↑(1 / R))) : ℂ).im =
        -s * (s₂ / R) * s * (ξ / R) + (Real.sin θw * c + Real.cos θw * s * (ξ / R)) * (s / R) := by
      rw [hexp_w]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hRne]; ring
    rw [hre, him]; ring
  rw [hnorm1, hnorm0]
  unfold parityF1 parityF2 parityF3
  change _ = s₂ * ((Real.sin (Real.pi / 2 * R) ^ 2 +
      2 * ξ ^ 2 * Real.cos (Real.pi / 2 * R) * (1 - Real.cos (Real.pi / 2 * R))) / (1 + ξ ^ 2) ^ 2) *
      Real.cos θw -
    s₂ * (2 * ξ / (1 + ξ ^ 2) ^ (3 / 2 : ℝ) * Real.sin (Real.pi / 2 * R) *
      (1 - Real.cos (Real.pi / 2 * R))) * Real.sin θw -
    (ξ ^ 2 + Real.cos (Real.pi / 2 * R)) ^ 2 / (1 + ξ ^ 2) ^ 2
  rw [hR32, h1mcos2, hcos2, hsin2]
  have h1ξ : (1 + ξ ^ 2 : ℝ) ≠ 0 := hpos.ne'
  have hcs_w : Real.cos θw ^ 2 + Real.sin θw ^ 2 = 1 := Real.cos_sq_add_sin_sq θw
  have hR4 : R ^ 4 = (1 + ξ ^ 2) ^ 2 := by
    calc R ^ 4 = (R ^ 2) ^ 2 := by ring
      _ = (1 + ξ ^ 2) ^ 2 := by rw [hRsq]
  have hR3 : R ^ 3 = R * (1 + ξ ^ 2) := by
    calc R ^ 3 = R * R ^ 2 := by ring
      _ = R * (1 + ξ ^ 2) := by rw [hRsq]
  have hcos_sq : Real.cos θw ^ 2 = 1 - Real.sin θw ^ 2 := by linarith
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = (1 - s ^ 2) ^ 2 := by rw [hc2]
  field_simp [hRne, h1ξ]
  ring_nf
  simp only [hR4, hR3, hRsq, hs2, hcos_sq, hc4, hc2]
  ring

/-- **Claim `c001` (Part 2 — Ideal & Always-On Dispersive Ramsey Parity, Eqs. (4), (B7)–(B12))**:
1. **Exact normal & reversed parity (Eqs. (B8)–(B11))**: Starting from $|g\rangle$ with cavity in
   Fock state $|n\rangle$ ($\xi = \chi n/\Omega$, wait phase $\theta_w = \chi n t_w$), the Ramsey
   sequence $U_2 U_w U_1 |g\rangle$ produces
   $P' = -\langle\sigma_z\rangle = f_1(\xi)\cos\theta_w - f_2(\xi)\sin\theta_w - f_3(\xi)$
   and (with reversed second pulse)
   $P'_{\mathrm{rev}} = -f_1(\xi)\cos\theta_w + f_2(\xi)\sin\theta_w - f_3(\xi)$.
2. **Exact offset cancellation (Eq. (4) & Eq. (B12))**:
   $P'_{\mathrm{cor}} = (P' - P'_{\mathrm{rev}})/2 = f_1(\xi)\cos\theta_w - f_2(\xi)\sin\theta_w$,
   eliminating the offset $-f_3(\xi)$ while retaining the scaling distortion.
3. **Ideal limit (Eq. (B7))**: At $\xi = 0$ and $\theta_w = n\pi$, $f_1(0) = 1$, $f_2(0) = 0$,
   $f_3(0) = 0$, so $P' = P'_{\mathrm{cor}} = (-1)^n$ and $p_e = (1 + (-1)^n)/2$.
4. **High-Fock degradation limit**: As $\xi \to +\infty$, $(f_1(\xi), f_2(\xi), f_3(\xi)) \to (0, 0, 1)$,
   so $P' \to -1$ (offset dominates) and $P'_{\mathrm{cor}} \to 0$ (contrast collapses). -/
public theorem ramsey_parity_dispersive_errors_eq4_eqB7_eqB12 :
    (∀ ξ θw : ℝ,
      let P' := ‖ramseyParityState 1 ξ θw 1‖ ^ 2 - ‖ramseyParityState 1 ξ θw 0‖ ^ 2
      let Prev' := ‖ramseyParityState (-1) ξ θw 1‖ ^ 2 - ‖ramseyParityState (-1) ξ θw 0‖ ^ 2
      P' = parityF1 ξ * Real.cos θw - parityF2 ξ * Real.sin θw - parityF3 ξ ∧
      Prev' = -parityF1 ξ * Real.cos θw + parityF2 ξ * Real.sin θw - parityF3 ξ ∧
      (P' - Prev') / 2 = parityF1 ξ * Real.cos θw - parityF2 ξ * Real.sin θw) ∧
    (parityF1 0 = 1 ∧ parityF2 0 = 0 ∧ parityF3 0 = 0 ∧
      ∀ n : ℕ,
        ‖ramseyParityState 1 0 (n * Real.pi) 1‖ ^ 2 - ‖ramseyParityState 1 0 (n * Real.pi) 0‖ ^ 2 =
          (-1 : ℝ) ^ n ∧
        ‖ramseyParityState 1 0 (n * Real.pi) 1‖ ^ 2 = (1 + (-1 : ℝ) ^ n) / 2) ∧
    (Tendsto parityF1 atTop (nhds 0) ∧
      Tendsto parityF2 atTop (nhds 0) ∧
      Tendsto parityF3 atTop (nhds 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ξ θw
    have h1 := ramsey_parity_z_expectation 1 ξ θw (Or.inl rfl)
    have h2 := ramsey_parity_z_expectation (-1) ξ θw (Or.inr rfl)
    refine ⟨by simpa using h1, by linarith, by linarith⟩
  · have hf1 : parityF1 0 = 1 := by unfold parityF1; simp [Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hf2 : parityF2 0 = 0 := by unfold parityF2; simp
    have hf3 : parityF3 0 = 0 := by unfold parityF3; simp [Real.cos_pi_div_two]
    refine ⟨hf1, hf2, hf3, fun n => ?_⟩
    have hz := ramsey_parity_z_expectation 1 0 (n * Real.pi) (Or.inl rfl)
    rw [hf1, hf2, hf3, Real.cos_nat_mul_pi] at hz
    have hnorm_sum :
        ‖ramseyParityState 1 0 (n * Real.pi) 1‖ ^ 2 +
          ‖ramseyParityState 1 0 (n * Real.pi) 0‖ ^ 2 = 1 := by
      -- Total norm squared is preserved by the unitary sequence
      have hu1 := rabiUnitary_unitary 0 1 (Real.pi / 2)
      have huw : (parityWaitUnitary (n * Real.pi)).conjTranspose *
          parityWaitUnitary (n * Real.pi) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [parityWaitUnitary, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj,
            ← Complex.exp_add]
      set U := rabiUnitary (-0) 1 (Real.pi / 2) * parityWaitUnitary (n * Real.pi) *
          rabiUnitary (-0) 1 (Real.pi / 2)
      have hUU : U.conjTranspose * U = 1 := by
        simp only [U, neg_zero, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        calc (rabiUnitary 0 1 (Real.pi / 2))ᴴ * ((parityWaitUnitary (↑n * Real.pi))ᴴ *
              ((rabiUnitary 0 1 (Real.pi / 2))ᴴ *
                (rabiUnitary 0 1 (Real.pi / 2) * (parityWaitUnitary (↑n * Real.pi) *
                  rabiUnitary 0 1 (Real.pi / 2)))))
            = (rabiUnitary 0 1 (Real.pi / 2))ᴴ * ((parityWaitUnitary (↑n * Real.pi))ᴴ *
                (((rabiUnitary 0 1 (Real.pi / 2))ᴴ * rabiUnitary 0 1 (Real.pi / 2)) *
                  (parityWaitUnitary (↑n * Real.pi) * rabiUnitary 0 1 (Real.pi / 2)))) := by
                simp only [Matrix.mul_assoc]
          _ = (rabiUnitary 0 1 (Real.pi / 2))ᴴ * (((parityWaitUnitary (↑n * Real.pi))ᴴ *
                parityWaitUnitary (↑n * Real.pi)) * rabiUnitary 0 1 (Real.pi / 2)) := by
                rw [hu1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [huw, Matrix.one_mul, hu1]
      have h00 := congr_fun (congr_fun hUU 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two, Fin.isValue] at h00
      have hpsi : ramseyParityState 1 0 (n * Real.pi) 0 = U 0 0 ∧
          ramseyParityState 1 0 (n * Real.pi) 1 = U 1 0 := by
        simp [ramseyParityState, U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hpsi.1, hpsi.2]
      have hre := congr_arg Complex.re h00
      simp only [Complex.add_re, Complex.one_re, Complex.star_def] at hre
      have : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
        have h0c : ((starRingEnd ℂ) (U 0 0) * U 0 0).re = ‖U 0 0‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        have h1c : ((starRingEnd ℂ) (U 1 0) * U 1 0).re = ‖U 1 0‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        linarith
      linarith
    refine ⟨by linarith, by linarith⟩
  · -- Asymptotic limits as ξ → +∞
    have hinv : Tendsto (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num)))
    have hf1_lim : Tendsto parityF1 atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun ξ => 5 / (1 + ξ ^ 2)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ _
        unfold parityF1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + ξ ^ 2) ^ 2)]
        have h1 : |Real.sin (Real.pi / 2 * √(1 + ξ ^ 2)) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _
        have h2 : |Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))| ≤ 1 := Real.abs_cos_le_one _
        have h3 : |1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))| ≤ 2 := by
          calc |1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))|
              ≤ |(1 : ℝ)| + |Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith
            _ = 2 := by norm_num
        have hnum : |Real.sin (Real.pi / 2 * √(1 + ξ ^ 2)) ^ 2 +
            2 * ξ ^ 2 * Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)) *
              (1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)))| ≤ 5 * (1 + ξ ^ 2) := by
          calc _ ≤ |Real.sin (Real.pi / 2 * √(1 + ξ ^ 2)) ^ 2| +
                |2 * ξ ^ 2 * Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)) *
                  (1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)))| := abs_add_le _ _
            _ ≤ 1 + 2 * ξ ^ 2 * 1 * 2 := by
                have habs : |2 * ξ ^ 2 * Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)) *
                    (1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)))| =
                    2 * ξ ^ 2 * (|Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))| *
                      |1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))|) := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ξ ^ 2), mul_assoc]
                have hprod : |Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))| *
                    |1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))| ≤ 1 * 2 :=
                  mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
                rw [habs]
                nlinarith [sq_nonneg ξ]
            _ ≤ 5 * (1 + ξ ^ 2) := by nlinarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (1 + ξ ^ 2)]
      · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (5 : ℝ))).mul hinv
    have hf2_lim : Tendsto parityF2 atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun ξ => 4 / (1 + ξ ^ 2)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
        unfold parityF2
        rw [Real.norm_eq_abs]
        have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
        have hR32 : (1 + ξ ^ 2) ^ (3 / 2 : ℝ) = (1 + ξ ^ 2) * √(1 + ξ ^ 2) := by
          have : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
          rw [this, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
        rw [hR32, abs_mul, abs_mul, abs_div, abs_of_nonneg (by linarith : 0 ≤ 2 * ξ),
          abs_of_pos (by positivity : (0 : ℝ) < (1 + ξ ^ 2) * √(1 + ξ ^ 2))]
        have hξR : ξ ≤ √(1 + ξ ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq hξ]
          exact Real.sqrt_le_sqrt (by linarith)
        have hfrac : 2 * ξ / ((1 + ξ ^ 2) * √(1 + ξ ^ 2)) ≤ 2 / (1 + ξ ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) hpos]
          nlinarith [Real.sqrt_pos.mpr hpos]
        have hs1 : |Real.sin (Real.pi / 2 * √(1 + ξ ^ 2))| ≤ 1 := Real.abs_sin_le_one _
        have hc2 : |1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))| ≤ 2 := by
          calc |1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))|
              ≤ |(1 : ℝ)| + |Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))| := abs_sub _ _
            _ ≤ 2 := by rw [abs_one]; linarith [Real.abs_cos_le_one (Real.pi / 2 * √(1 + ξ ^ 2))]
        calc 2 * ξ / ((1 + ξ ^ 2) * √(1 + ξ ^ 2)) *
              |Real.sin (Real.pi / 2 * √(1 + ξ ^ 2))| *
              |1 - Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))|
            ≤ 2 / (1 + ξ ^ 2) * 1 * 2 := by
              have h1 : 2 * ξ / ((1 + ξ ^ 2) * √(1 + ξ ^ 2)) *
                  |Real.sin (Real.pi / 2 * √(1 + ξ ^ 2))| ≤ 2 / (1 + ξ ^ 2) * 1 :=
                mul_le_mul hfrac hs1 (abs_nonneg _) (by positivity)
              exact mul_le_mul h1 hc2 (abs_nonneg _) (by positivity)
          _ = 4 / (1 + ξ ^ 2) := by ring
      · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (4 : ℝ))).mul hinv
    have hf3_lim : Tendsto parityF3 atTop (nhds 1) := by
      -- parityF3 ξ = (1 + (cos(...) - 1)/(1 + ξ^2))^2 → (1 + 0)^2 = 1
      have hterm : Tendsto (fun ξ : ℝ => (Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)) - 1) / (1 + ξ ^ 2))
          atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun ξ => 2 / (1 + ξ ^ 2)) ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ _
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]
          have hc : |Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)) - 1| ≤ 2 := by
            calc |Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)) - 1|
                ≤ |Real.cos (Real.pi / 2 * √(1 + ξ ^ 2))| + |(1 : ℝ)| := abs_sub _ _
              _ ≤ 2 := by rw [abs_one]; linarith [Real.abs_cos_le_one (Real.pi / 2 * √(1 + ξ ^ 2))]
          exact div_le_div_of_nonneg_right hc (by positivity)
        · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
      have hsq_lim : Tendsto (fun ξ : ℝ =>
          (1 + (Real.cos (Real.pi / 2 * √(1 + ξ ^ 2)) - 1) / (1 + ξ ^ 2)) ^ 2)
          atTop (nhds ((1 + 0) ^ 2)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add hterm).pow 2
      rw [add_zero, one_pow] at hsq_lim
      refine hsq_lim.congr fun ξ => ?_
      unfold parityF3
      have hpos : (1 + ξ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]; ring
    exact ⟨hf1_lim, hf2_lim, hf3_lim⟩

/-! ### Section 2: Pure-Dephasing Lindblad Master Equation (`c002`) -/

/-- Single-qubit density matrix parameterized by Bloch coordinates $(x, y, z) \in \mathbb{R}^3$:
$\rho(x, y, z) = \frac{1}{2}(I + x\sigma_x + y\sigma_y + z\sigma_z)$. -/
public noncomputable def blochDensity (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + (x : ℂ) • sigmaX + (y : ℂ) • sigmaY + (z : ℂ) • sigmaZ)

/-- Pure-dephasing Lindblad generator from Appendix C.1 Eq. (C3):
$\mathcal{L}(\rho) = -i [(\Omega/2)\sigma_y, \rho] + \hat{J}\rho\hat{J}^\dagger - \frac{1}{2}(\hat{J}^\dagger \hat{J}\rho + \rho \hat{J}^\dagger \hat{J})$
with $\hat{J} = \sqrt{2/T_\phi} |e\rangle\langle e|$. -/
public noncomputable def dephasingLindblad (Ω Tφ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let H := ((Ω / 2 : ℝ) : ℂ) • sigmaY
  let J := ((√(2 / Tφ) : ℝ) : ℂ) • projE
  ((-Complex.I) • (H * ρ - ρ * H) + J * ρ * J.conjTranspose -
    ((1 / 2 : ℝ) : ℂ) • (J.conjTranspose * J * ρ + ρ * (J.conjTranspose * J)))

/-- Exact Bloch $z(t)$ trajectory for the pure-dephasing driven qubit ODE
$\ddot{z} + \frac{1}{T_\phi}\dot{z} + \Omega^2 z = 0$ with $z(0) = 1$, $\dot{z}(0) = 0$,
parametrized by dimensionless damping $\gamma = 1/(2 T_\phi \Omega)$ and phase $\tau = \Omega t$. -/
public noncomputable def lindbladBlochZ (γ τ : ℝ) : ℝ :=
  if γ < 1 then
    let s := √(1 - γ ^ 2)
    Real.exp (-γ * τ) * (Real.cos (s * τ) + (γ / s) * Real.sin (s * τ))
  else if γ = 1 then
    Real.exp (-τ) * (1 + τ)
  else
    let s := √(γ ^ 2 - 1)
    Real.exp (-γ * τ) *
      (((γ + s) / (2 * s)) * Real.exp (s * τ) + ((-γ + s) / (2 * s)) * Real.exp (-s * τ))

/-- Exact Lindblad excited-state transfer weight $w_{\mathrm{exact}}(\gamma) = (1 - z(\pi))/2$
at $t_{\mathrm{sel}} = \pi/\Omega$ across all three damping regimes ($\gamma < 1$, $\gamma = 1$,
$\gamma > 1$), matching Appendix C.1 Eq. (C4). -/
public noncomputable def exactDephasingWeight (γ : ℝ) : ℝ :=
  (1 - lindbladBlochZ γ Real.pi) / 2

/-- Small-dephasing approximation $w_{\mathrm{approx}}(\gamma) = \frac{1}{2}(1 + e^{-\gamma\pi})$
from main-text Eq. (5) and Appendix C.1 Eq. (C5) (with $\gamma\pi = t_{\mathrm{sel}}/(2 T_\phi)$). -/
public noncomputable def approxDephasingWeight (γ : ℝ) : ℝ :=
  (1 + Real.exp (-γ * Real.pi)) / 2

private lemma bloch_lindblad_identity (Ω Tφ x y z : ℝ) (hT : 0 < Tφ) :
    dephasingLindblad Ω Tφ (blochDensity x y z) =
      ((1 / 2 : ℝ) : ℂ) •
        (((Ω * z - x / Tφ : ℝ) : ℂ) • sigmaX +
         ((-y / Tφ : ℝ) : ℂ) • sigmaY +
         ((-Ω * x : ℝ) : ℂ) • sigmaZ) := by
  have hsq : √(2 / Tφ) ^ 2 = 2 / Tφ := Real.sq_sqrt (by positivity)
  have hsqc : (√(2 / Tφ) : ℂ) * (√(2 / Tφ) : ℂ) = ((2 / Tφ : ℝ) : ℂ) := by
    have : (√(2 / Tφ) : ℂ) * (√(2 / Tφ) : ℂ) = ((√(2 / Tφ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, hsq]
  have h2 : (√(2 / Tφ) : ℂ) * (√(2 / Tφ) : ℂ) = (2 : ℂ) / (Tφ : ℂ) := by
    rw [hsqc]; push_cast; rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dephasingLindblad, blochDensity, sigmaX, sigmaY, sigmaZ, projE,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.mk_zero, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Complex.star_def, map_mul, map_zero, map_one,
      Complex.conj_ofReal, ite_true, ite_false, Fin.reduceEq]
  · push_cast; ring_nf; rw [Complex.I_sq]; ring
  · have h2sq : (√(2 / Tφ) : ℂ) ^ 2 = (2 : ℂ) / (Tφ : ℂ) := by rw [sq, h2]
    ring_nf; rw [show (√(Tφ⁻¹ * 2) : ℂ) ^ 2 = (2 : ℂ) / (Tφ : ℂ) by
      rw [show Tφ⁻¹ * 2 = 2 / Tφ by ring, h2sq], Complex.I_sq]; push_cast; ring
  · have h2sq : (√(2 / Tφ) : ℂ) ^ 2 = (2 : ℂ) / (Tφ : ℂ) := by rw [sq, h2]
    ring_nf; rw [show (√(Tφ⁻¹ * 2) : ℂ) ^ 2 = (2 : ℂ) / (Tφ : ℂ) by
      rw [show Tφ⁻¹ * 2 = 2 / Tφ by ring, h2sq], Complex.I_sq]; push_cast; ring
  · have h2sq : (√(2 / Tφ) : ℂ) ^ 2 = (2 : ℂ) / (Tφ : ℂ) := by rw [sq, h2]
    ring_nf; rw [show (√(Tφ⁻¹ * 2) : ℂ) ^ 2 = (2 : ℂ) / (Tφ : ℂ) by
      rw [show Tφ⁻¹ * 2 = 2 / Tφ by ring, h2sq], Complex.I_sq]; push_cast; ring

private lemma lindbladBlochZ_ode (γ τ : ℝ) (hγ : 0 < γ) :
    let x := fun u =>
      if γ < 1 then
        let s := √(1 - γ ^ 2)
        Real.exp (-γ * u) * (Real.sin (s * u) / s)
      else if γ = 1 then
        u * Real.exp (-u)
      else
        let s := √(γ ^ 2 - 1)
        Real.exp (-γ * u) * ((Real.exp (s * u) - Real.exp (-s * u)) / (2 * s))
    HasDerivAt (fun u => lindbladBlochZ γ u) (-x τ) τ ∧
    HasDerivAt x (lindbladBlochZ γ τ - 2 * γ * x τ) τ ∧
    lindbladBlochZ γ 0 = 1 ∧ x 0 = 0 := by
  dsimp only
  by_cases hlt : γ < 1
  · set s := √(1 - γ ^ 2)
    have h1g : 0 < 1 - γ ^ 2 := by nlinarith
    have hspos : 0 < s := Real.sqrt_pos.mpr h1g
    have hsne : s ≠ 0 := hspos.ne'
    have hssq : s ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt h1g.le
    have hZ_eq : (fun u => lindbladBlochZ γ u) =
        fun u => Real.exp (-γ * u) * (Real.cos (s * u) + (γ / s) * Real.sin (s * u)) := by
      ext u; unfold lindbladBlochZ; simp [hlt, s]
    have hX_eq : (fun u => if γ < 1 then Real.exp (-γ * u) * (Real.sin (√(1 - γ ^ 2) * u) / √(1 - γ ^ 2))
        else if γ = 1 then u * Real.exp (-u)
        else Real.exp (-γ * u) * ((Real.exp (√(γ ^ 2 - 1) * u) -
          Real.exp (-√(γ ^ 2 - 1) * u)) / (2 * √(γ ^ 2 - 1)))) =
        fun u => Real.exp (-γ * u) * (Real.sin (s * u) / s) := by
      ext u; simp [hlt, s]
    have hZ_pt : lindbladBlochZ γ τ =
        Real.exp (-γ * τ) * (Real.cos (s * τ) + (γ / s) * Real.sin (s * τ)) := by
      simpa using congr_fun hZ_eq τ
    have hZ_0 : lindbladBlochZ γ 0 = 1 := by
      simpa using congr_fun hZ_eq 0
    have hexp : HasDerivAt (fun u => Real.exp (-γ * u)) (Real.exp (-γ * τ) * (-γ)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-γ)).exp
    have hcos : HasDerivAt (fun u => Real.cos (s * u)) (-Real.sin (s * τ) * s) τ := by
      simpa using ((hasDerivAt_id τ).const_mul s).cos
    have hsin : HasDerivAt (fun u => Real.sin (s * u)) (Real.cos (s * τ) * s) τ := by
      simpa using ((hasDerivAt_id τ).const_mul s).sin
    refine ⟨?_, ?_, hZ_0, ?_⟩
    · rw [hZ_eq]; simp only [hlt, ite_true]
      have hinner : HasDerivAt (fun u => Real.cos (s * u) + (γ / s) * Real.sin (s * u))
          (-Real.sin (s * τ) * s + (γ / s) * (Real.cos (s * τ) * s)) τ :=
        hcos.add (hsin.const_mul (γ / s))
      have hd := hexp.mul hinner
      refine hd.congr_deriv ?_
      field_simp [hsne]; ring_nf; rw [hssq]; ring
    · rw [hX_eq, hZ_pt]; simp only [hlt, ite_true]
      have hd := hexp.mul (hsin.div_const s)
      refine hd.congr_deriv ?_
      field_simp [hsne]; ring
    · simp [hlt]
  · by_cases heq : γ = 1
    · subst heq
      have hZ_eq : (fun u => lindbladBlochZ 1 u) = fun u => Real.exp (-u) * (1 + u) := by
        ext u; unfold lindbladBlochZ; simp
      have hX_eq : (fun u => if (1 : ℝ) < 1 then Real.exp (-1 * u) * (Real.sin (√(1 - 1 ^ 2) * u) / √(1 - 1 ^ 2))
          else if (1 : ℝ) = 1 then u * Real.exp (-u)
          else Real.exp (-1 * u) * ((Real.exp (√(1 ^ 2 - 1) * u) -
            Real.exp (-√(1 ^ 2 - 1) * u)) / (2 * √(1 ^ 2 - 1)))) =
          fun u => u * Real.exp (-u) := by
        ext u; simp
      have hexp : HasDerivAt (fun u => Real.exp (-u)) (Real.exp (-τ) * (-1)) τ := by
        simpa using (hasDerivAt_id τ).neg.exp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hZ_eq]; simp only [lt_irrefl, ite_false, ite_true]
        have hinner : HasDerivAt (fun u : ℝ => 1 + u) (0 + 1) τ :=
          (hasDerivAt_const τ (1 : ℝ)).add (hasDerivAt_id τ)
        have hd := hexp.mul hinner
        exact hd.congr_deriv (by ring)
      · rw [hX_eq]; simp only [lt_irrefl, ite_false, ite_true, congr_fun hZ_eq τ]
        have hd := (hasDerivAt_id τ).mul hexp
        exact hd.congr_deriv (by dsimp [id]; ring)
      · rw [congr_fun hZ_eq 0]; simp
      · simp
    · have hgt : 1 < γ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      set s := √(γ ^ 2 - 1)
      have hg1 : 0 < γ ^ 2 - 1 := by nlinarith
      have hspos : 0 < s := Real.sqrt_pos.mpr hg1
      have hsne : s ≠ 0 := hspos.ne'
      have hssq : s ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt hg1.le
      have hZ_eq : (fun u => lindbladBlochZ γ u) =
          fun u => Real.exp (-γ * u) *
            (((γ + s) / (2 * s)) * Real.exp (s * u) + ((-γ + s) / (2 * s)) * Real.exp (-s * u)) := by
        ext u; unfold lindbladBlochZ; simp [hlt, heq, s]
      have hX_eq : (fun u => if γ < 1 then Real.exp (-γ * u) * (Real.sin (√(1 - γ ^ 2) * u) / √(1 - γ ^ 2))
          else if γ = 1 then u * Real.exp (-u)
          else Real.exp (-γ * u) * ((Real.exp (√(γ ^ 2 - 1) * u) -
            Real.exp (-√(γ ^ 2 - 1) * u)) / (2 * √(γ ^ 2 - 1)))) =
          fun u => Real.exp (-γ * u) * ((Real.exp (s * u) - Real.exp (-s * u)) / (2 * s)) := by
        ext u; simp [hlt, heq, s]
      have hZ_pt : lindbladBlochZ γ τ = Real.exp (-γ * τ) *
          (((γ + s) / (2 * s)) * Real.exp (s * τ) + ((-γ + s) / (2 * s)) * Real.exp (-s * τ)) := by
        simpa using congr_fun hZ_eq τ
      have hexp : HasDerivAt (fun u => Real.exp (-γ * u)) (Real.exp (-γ * τ) * (-γ)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-γ)).exp
      have hep : HasDerivAt (fun u => Real.exp (s * u)) (Real.exp (s * τ) * s) τ := by
        simpa using ((hasDerivAt_id τ).const_mul s).exp
      have hem : HasDerivAt (fun u => Real.exp (-s * u)) (Real.exp (-s * τ) * (-s)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-s)).exp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hZ_eq]; simp only [hlt, heq, ite_false]
        have hinner : HasDerivAt
            (fun u => ((γ + s) / (2 * s)) * Real.exp (s * u) +
              ((-γ + s) / (2 * s)) * Real.exp (-s * u))
            (((γ + s) / (2 * s)) * (Real.exp (s * τ) * s) +
              ((-γ + s) / (2 * s)) * (Real.exp (-s * τ) * (-s))) τ :=
          (hep.const_mul ((γ + s) / (2 * s))).add (hem.const_mul ((-γ + s) / (2 * s)))
        have hd := hexp.mul hinner
        refine hd.congr_deriv ?_
        field_simp [hsne]; ring_nf; rw [hssq]; ring
      · rw [hX_eq, hZ_pt]; simp only [hlt, heq, ite_false]
        have hinner : HasDerivAt
            (fun u => (Real.exp (s * u) - Real.exp (-s * u)) / (2 * s))
            ((Real.exp (s * τ) * s - Real.exp (-s * τ) * (-s)) / (2 * s)) τ :=
          (hep.sub hem).div_const (2 * s)
        have hd := hexp.mul hinner
        refine hd.congr_deriv ?_
        field_simp [hsne]; ring
      · rw [congr_fun hZ_eq 0]; simp; field_simp [hsne]; ring
      · simp [hlt, heq]

/-- **Claim `c002` (Pure-Dephasing Lindblad Dynamics for Excitation Counting vs Parity,
Eqs. (5)–(6), (C3)–(C6))**:
1. **Bloch-Lindblad equivalence (Eq. (C3))**: For any qubit density matrix $\rho(x, y, z)$,
   the Lindblad master equation with $H = (\Omega/2)\sigma_y$ and $\hat{J} = \sqrt{2/T_\phi}|e\rangle\langle e|$
   reduces exactly to $\dot{x} = \Omega z - x/T_\phi$, $\dot{y} = -y/T_\phi$, $\dot{z} = -\Omega x$.
2. **Exact closed-form Lindblad solution (Eq. (C4))**: For every $\Omega > 0$ and $T_\phi > 0$
   with $\gamma = 1/(2 T_\phi \Omega)$, the trajectory $\rho(t) = \mathrm{blochDensity}(x(\Omega t), 0, z(\Omega t))$
   starts at $|g\rangle\langle g|$ and satisfies $\dot{\rho}(t) = \mathcal{L}(\rho(t))$ across all
   three regimes ($\gamma < 1$, $\gamma = 1$, $\gamma > 1$), with excited-state probability at
   $t_{\mathrm{sel}} = \pi/\Omega$ equal to `exactDephasingWeight γ`.
3. **Second-order small-dephasing validity & ideal lower bound (Eq. (5) / Eq. (C5))**:
   - The small-dephasing formula satisfies $\frac{1}{2} < w_{\mathrm{approx}}(\gamma) \le 1$ for
     all $\gamma \ge 0$, with $\lim_{\gamma \to \infty} w_{\mathrm{approx}}(\gamma) = \frac{1}{2}$
     and $\gamma\pi = t_{\mathrm{sel}}/(2 T_\phi)$;
   - As $\gamma \to 0^+$, the exact Lindblad solution matches Eq. (5)/(C5) to second order in $\gamma$:
     $|w_{\mathrm{exact}}(\gamma) - w_{\mathrm{approx}}(\gamma)| / \gamma^2 \to 0$.
4. **Parity pure-dephasing exponential decay (Eq. (6) / Eq. (C6))**:
   Under wait-time off-diagonal dephasing by $e^{-t_w/T_\phi}$, $P' = 2p'_e - 1 = P e^{-t_w/T_\phi}$,
   which vanishes exponentially as $T_\phi \to 0^+$ for any $t_w > 0$. -/
public theorem pure_dephasing_lindblad_and_parity_decay_eq5_eq6_eqC3_eqC6 :
    (∀ Ω Tφ x y z : ℝ, 0 < Tφ →
      dephasingLindblad Ω Tφ (blochDensity x y z) =
        ((1 / 2 : ℝ) : ℂ) •
          (((Ω * z - x / Tφ : ℝ) : ℂ) • sigmaX +
           ((-y / Tφ : ℝ) : ℂ) • sigmaY +
           ((-Ω * x : ℝ) : ℂ) • sigmaZ)) ∧
    (∀ Ω Tφ : ℝ, 0 < Ω → 0 < Tφ →
      let γ := 1 / (2 * Tφ * Ω)
      let x := fun u =>
        if γ < 1 then Real.exp (-γ * u) * (Real.sin (√(1 - γ ^ 2) * u) / √(1 - γ ^ 2))
        else if γ = 1 then u * Real.exp (-u)
        else Real.exp (-γ * u) * ((Real.exp (√(γ ^ 2 - 1) * u) -
          Real.exp (-√(γ ^ 2 - 1) * u)) / (2 * √(γ ^ 2 - 1)))
      blochDensity (x 0) 0 (lindbladBlochZ γ 0) = !![1, 0; 0, 0] ∧
      (∀ t : ℝ, ∀ i j : Fin 2,
        HasDerivAt (fun s => blochDensity (x (Ω * s)) 0 (lindbladBlochZ γ (Ω * s)) i j)
          (dephasingLindblad Ω Tφ (blochDensity (x (Ω * t)) 0 (lindbladBlochZ γ (Ω * t))) i j) t) ∧
      (blochDensity (x (Ω * (Real.pi / Ω))) 0 (lindbladBlochZ γ (Ω * (Real.pi / Ω))) 1 1).re =
        exactDephasingWeight γ) ∧
    ((∀ γ : ℝ, 0 ≤ γ → 1 / 2 < approxDephasingWeight γ ∧ approxDephasingWeight γ ≤ 1) ∧
      (∀ tsel Tφ : ℝ, 0 < tsel → 0 < Tφ →
        approxDephasingWeight (1 / (2 * Tφ * (Real.pi / tsel))) =
          (1 + Real.exp (-tsel / (2 * Tφ))) / 2) ∧
      Tendsto (fun γ => (exactDephasingWeight γ - approxDephasingWeight γ) / γ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ P tw Tφ : ℝ,
      let pe' := (1 + P * Real.exp (-tw / Tφ)) / 2
      2 * pe' - 1 = P * Real.exp (-tw / Tφ) ∧
      (0 < tw → Tendsto (fun T : ℝ => P * Real.exp (-tw / T)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) := by
  refine ⟨fun Ω Tφ x y z hT => bloch_lindblad_identity Ω Tφ x y z hT, ?_, ?_, ?_⟩
  · intro Ω Tφ hΩ hT
    set γ := 1 / (2 * Tφ * Ω)
    have hγ : 0 < γ := by positivity
    set x := fun u =>
      if γ < 1 then Real.exp (-γ * u) * (Real.sin (√(1 - γ ^ 2) * u) / √(1 - γ ^ 2))
      else if γ = 1 then u * Real.exp (-u)
      else Real.exp (-γ * u) * ((Real.exp (√(γ ^ 2 - 1) * u) -
        Real.exp (-√(γ ^ 2 - 1) * u)) / (2 * √(γ ^ 2 - 1)))
    have hode0 := lindbladBlochZ_ode γ 0 hγ
    refine ⟨?_, ?_, ?_⟩
    · rw [hode0.2.2.1, hode0.2.2.2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [blochDensity, sigmaX, sigmaY, sigmaZ]; ring
    · intro t i j
      have hode := lindbladBlochZ_ode γ (Ω * t) hγ
      have hlin : HasDerivAt (fun s => Ω * s) Ω t := by
        simpa using (hasDerivAt_id t).const_mul Ω
      have hzd : HasDerivAt (fun s => lindbladBlochZ γ (Ω * s)) (-x (Ω * t) * Ω) t :=
        hode.1.comp t hlin
      have hxd : HasDerivAt (fun s => x (Ω * s)) ((lindbladBlochZ γ (Ω * t) - 2 * γ * x (Ω * t)) * Ω) t :=
        hode.2.1.comp t hlin
      have h2γΩ : 2 * γ * Ω = 1 / Tφ := by simp only [γ]; field_simp [hΩ.ne', hT.ne']
      rw [bloch_lindblad_identity Ω Tφ (x (Ω * t)) 0 (lindbladBlochZ γ (Ω * t)) hT]
      have hstep : (lindbladBlochZ γ (Ω * t) - 2 * γ * x (Ω * t)) * Ω =
          Ω * lindbladBlochZ γ (Ω * t) - x (Ω * t) / Tφ := by
        calc (lindbladBlochZ γ (Ω * t) - 2 * γ * x (Ω * t)) * Ω
            = Ω * lindbladBlochZ γ (Ω * t) - (2 * γ * Ω) * x (Ω * t) := by ring
          _ = Ω * lindbladBlochZ γ (Ω * t) - x (Ω * t) / Tφ := by rw [h2γΩ]; ring
      fin_cases i <;> fin_cases j
      · change HasDerivAt (fun s => blochDensity (x (Ω * s)) 0 (lindbladBlochZ γ (Ω * s)) 0 0) _ t
        have hfn : (fun s => blochDensity (x (Ω * s)) 0 (lindbladBlochZ γ (Ω * s)) 0 0) =
            fun s => ((1 / 2 : ℝ) : ℂ) * (1 + (lindbladBlochZ γ (Ω * s) : ℂ)) := by
          ext s; simp [blochDensity, sigmaX, sigmaY, sigmaZ]
        rw [hfn]
        have hd := ((hasDerivAt_const t (1 : ℂ)).add (hasDerivAt_ofReal_comp hzd)).const_mul ((1 / 2 : ℝ) : ℂ)
        refine hd.congr_deriv ?_
        simp [sigmaX, sigmaY, sigmaZ]; ring
      · change HasDerivAt (fun s => blochDensity (x (Ω * s)) 0 (lindbladBlochZ γ (Ω * s)) 0 1) _ t
        have hfn : (fun s => blochDensity (x (Ω * s)) 0 (lindbladBlochZ γ (Ω * s)) 0 1) =
            fun s => ((1 / 2 : ℝ) : ℂ) * (x (Ω * s) : ℂ) := by
          ext s; simp [blochDensity, sigmaX, sigmaY, sigmaZ]
        rw [hfn]
        have hd := (hasDerivAt_ofReal_comp hxd).const_mul ((1 / 2 : ℝ) : ℂ)
        refine hd.congr_deriv ?_
        rw [hstep]; simp [sigmaX, sigmaY, sigmaZ]
      · change HasDerivAt (fun s => blochDensity (x (Ω * s)) 0 (lindbladBlochZ γ (Ω * s)) 1 0) _ t
        have hfn : (fun s => blochDensity (x (Ω * s)) 0 (lindbladBlochZ γ (Ω * s)) 1 0) =
            fun s => ((1 / 2 : ℝ) : ℂ) * (x (Ω * s) : ℂ) := by
          ext s; simp [blochDensity, sigmaX, sigmaY, sigmaZ]
        rw [hfn]
        have hd := (hasDerivAt_ofReal_comp hxd).const_mul ((1 / 2 : ℝ) : ℂ)
        refine hd.congr_deriv ?_
        rw [hstep]; simp [sigmaX, sigmaY, sigmaZ]
      · change HasDerivAt (fun s => blochDensity (x (Ω * s)) 0 (lindbladBlochZ γ (Ω * s)) 1 1) _ t
        have hfn : (fun s => blochDensity (x (Ω * s)) 0 (lindbladBlochZ γ (Ω * s)) 1 1) =
            fun s => ((1 / 2 : ℝ) : ℂ) * (1 - (lindbladBlochZ γ (Ω * s) : ℂ)) := by
          ext s; simp [blochDensity, sigmaX, sigmaY, sigmaZ]; ring
        rw [hfn]
        have hd := ((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_ofReal_comp hzd)).const_mul ((1 / 2 : ℝ) : ℂ)
        refine hd.congr_deriv ?_
        simp [sigmaX, sigmaY, sigmaZ]; ring
    · have hΩπ : Ω * (Real.pi / Ω) = Real.pi := mul_div_cancel₀ Real.pi hΩ.ne'
      rw [hΩπ]
      unfold exactDephasingWeight blochDensity sigmaX sigmaY sigmaZ
      simp [Fin.isValue]; ring
  · refine ⟨?_, ?_, ?_⟩
    · intro γ hγ
      unfold approxDephasingWeight
      have hpos : 0 < Real.exp (-γ * Real.pi) := Real.exp_pos _
      have hle1 : Real.exp (-γ * Real.pi) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      exact ⟨by linarith, by linarith⟩
    · intro tsel Tφ htsel hTφ
      unfold approxDephasingWeight
      congr 2; congr 1; field_simp [htsel.ne', hTφ.ne', Real.pi_pos.ne']
    · -- Second-order Taylor agreement: |w_exact(γ) - w_approx(γ)| / γ^2 → 0 as γ → 0^+
      -- For 0 < γ < 1/2: 1 - √(1-γ^2) = γ^2 / (1 + √(1-γ^2)) ≤ γ^2.
      -- Writing δ = π (1 - √(1-γ^2)) ∈ (0, π γ^2]:
      -- cos(√(1-γ^2) π) = -cos δ, sin(√(1-γ^2) π) = sin δ,
      -- so 1 + cos(s π) + (γ/s) sin(s π) = (1 - cos δ) + (γ/s) sin δ,
      -- with 0 ≤ 1 - cos δ ≤ δ^2/2 ≤ (π^2/2) γ^4 and 0 ≤ (γ/s) sin δ ≤ (γ/s) δ ≤ (2 π) γ^3!
      refine squeeze_zero_norm' (a := fun γ => (Real.pi ^ 2 / 4 * γ ^ 2 + Real.pi * γ)) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with γ hγ
        rcases hγ with ⟨hγpos, hγlt⟩
        have hlt1 : γ < 1 := by linarith
        set s := √(1 - γ ^ 2)
        have hs_ge : 1 / 2 ≤ s := by
          have : (1 / 2 : ℝ) ^ 2 ≤ 1 - γ ^ 2 := by nlinarith
          calc (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ √(1 - γ ^ 2) := Real.sqrt_le_sqrt this
        have hs_le : s ≤ 1 := by
          calc s ≤ √1 := Real.sqrt_le_sqrt (by nlinarith)
            _ = 1 := Real.sqrt_one
        have hδ_eq : 1 - s = γ ^ 2 / (1 + s) := by
          have h1s : 1 + s ≠ 0 := by linarith
          field_simp [h1s]
          have : s ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt (by nlinarith)
          nlinarith
        set δ := Real.pi * (1 - s)
        have hδ_nn : 0 ≤ δ := mul_nonneg Real.pi_pos.le (by linarith)
        have hδ_le : δ ≤ Real.pi * γ ^ 2 := by
          have : 1 - s ≤ γ ^ 2 := by
            rw [hδ_eq]
            exact div_le_self (sq_nonneg γ) (by linarith)
          exact mul_le_mul_of_nonneg_left this Real.pi_pos.le
        have hcos_id : Real.cos (s * Real.pi) = -Real.cos δ := by
          have : s * Real.pi = Real.pi - δ := by simp only [δ]; ring
          rw [this, Real.cos_pi_sub]
        have hsin_id : Real.sin (s * Real.pi) = Real.sin δ := by
          have : s * Real.pi = Real.pi - δ := by simp only [δ]; ring
          rw [this, Real.sin_pi_sub]
        have hdiff : exactDephasingWeight γ - approxDephasingWeight γ =
            -(Real.exp (-γ * Real.pi) / 2) * ((1 - Real.cos δ) + (γ / s) * Real.sin δ) := by
          unfold exactDephasingWeight approxDephasingWeight lindbladBlochZ
          simp only [hlt1, ite_true]
          rw [hcos_id, hsin_id]; ring
        rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hγpos)]
        have h1mc : 0 ≤ 1 - Real.cos δ ∧ 1 - Real.cos δ ≤ δ ^ 2 / 2 := by
          refine ⟨by linarith [Real.cos_le_one δ], ?_⟩
          have hcos_lb : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
          linarith
        have hsin_b : 0 ≤ Real.sin δ ∧ Real.sin δ ≤ δ := by
          have hδ_pi : δ ≤ Real.pi := by
            have : 1 - s ≤ 1 := by linarith
            simpa [δ] using mul_le_mul_of_nonneg_left this Real.pi_pos.le
          exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hδ_nn hδ_pi, Real.sin_le hδ_nn⟩
        have hexp_le : Real.exp (-γ * Real.pi) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
        have hnum_abs : |-(Real.exp (-γ * Real.pi) / 2) *
            ((1 - Real.cos δ) + (γ / s) * Real.sin δ)| ≤
            (Real.pi ^ 2 / 4 * γ ^ 2 + Real.pi * γ) * γ ^ 2 := by
          have hterm_nn : 0 ≤ (1 - Real.cos δ) + (γ / s) * Real.sin δ :=
            add_nonneg h1mc.1 (mul_nonneg (by positivity) hsin_b.1)
          rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.exp (-γ * Real.pi) / 2),
            abs_of_nonneg hterm_nn]
          have hδ2 : δ ^ 2 ≤ Real.pi ^ 2 * γ ^ 4 := by
            have := mul_le_mul hδ_le hδ_le hδ_nn (by positivity)
            nlinarith
          have hγs : γ / s ≤ 2 * γ := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have hterm2 : (γ / s) * Real.sin δ ≤ 2 * Real.pi * γ ^ 3 := by
            calc (γ / s) * Real.sin δ ≤ (2 * γ) * δ :=
                  mul_le_mul hγs hsin_b.2 hsin_b.1 (by positivity)
              _ ≤ (2 * γ) * (Real.pi * γ ^ 2) :=
                  mul_le_mul_of_nonneg_left hδ_le (by positivity)
              _ = 2 * Real.pi * γ ^ 3 := by ring
          calc Real.exp (-γ * Real.pi) / 2 * ((1 - Real.cos δ) + (γ / s) * Real.sin δ)
              ≤ (1 / 2) * (Real.pi ^ 2 * γ ^ 4 / 2 + 2 * Real.pi * γ ^ 3) := by
                have hsum_le : (1 - Real.cos δ) + (γ / s) * Real.sin δ ≤
                    Real.pi ^ 2 * γ ^ 4 / 2 + 2 * Real.pi * γ ^ 3 := by linarith
                exact mul_le_mul (by linarith) hsum_le hterm_nn (by norm_num)
            _ = (Real.pi ^ 2 / 4 * γ ^ 2 + Real.pi * γ) * γ ^ 2 := by ring
        rw [div_le_iff₀ (sq_pos_of_pos hγpos)]
        exact hnum_abs
      · have h0 : Tendsto (fun γ : ℝ => Real.pi ^ 2 / 4 * γ ^ 2 + Real.pi * γ)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 4 * 0 ^ 2 + Real.pi * 0)) :=
          (((tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.pow 2)))).add
            (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)))
        simpa using h0
  · intro P tw Tφ
    refine ⟨by ring, fun htw => ?_⟩
    have hinv : Tendsto (fun T : ℝ => -tw / T) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
      have : (fun T : ℝ => -tw / T) = fun T => (-tw) * T⁻¹ := by ext T; ring
      rw [this]
      exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_inv_nhdsGT_zero
    simpa using (tendsto_const_nhds (x := P)).mul (Real.tendsto_exp_atBot.comp hinv)

/-! ### Section 3: Qubit Residual Thermal Population (`c003`) -/

/-- **Claim `c003` (Qubit Thermal Population Scaling, Offset, and Exact Inversion,
Appendix C.2 Eqs. (C7)–(C11))**:
For an ancillary qubit initialized in thermal mixture $\rho_q^{\mathrm{th}} = (1-\lambda)|g\rangle\langle g|
+ \lambda|e\rangle\langle e|$ and normalized cavity distribution $\sum_j p_j = 1$:
1. Excitation-number mapping produces $p'_n = (1-\lambda) p_n + \lambda \sum_{j \neq n} p_j =
   (1 - 2\lambda) p_n + \lambda$ (Eqs. (C8)–(C9)), inverted exactly for $\lambda \neq 1/2$ by
   $p_n = (p'_n - \lambda)/(1 - 2\lambda)$.
2. Parity mapping produces $p'_e = (1-\lambda)\frac{1+P}{2} + \lambda\frac{1-P}{2}$ and
   $P' = 2 p'_e - 1 = (1 - 2\lambda) P$ (Eqs. (C10)–(C11)), a pure scaling error inverted
   exactly for $\lambda \neq 1/2$ by $P = P'/(1 - 2\lambda)$. -/
public theorem thermal_population_scaling_and_correction_eqC8_eqC11 :
    (∀ {D : ℕ} (p : Fin D → ℝ) (n : Fin D) (lam : ℝ),
      ∑ j : Fin D, p j = 1 →
      let pn' := (1 - lam) * p n + lam * ∑ j ∈ Finset.univ.erase n, p j
      pn' = (1 - 2 * lam) * p n + lam ∧
      (lam ≠ 1 / 2 → (pn' - lam) / (1 - 2 * lam) = p n)) ∧
    (∀ P lam : ℝ,
      let pe' := (1 - lam) * ((1 + P) / 2) + lam * ((1 - P) / 2)
      let P' := 2 * pe' - 1
      P' = (1 - 2 * lam) * P ∧
      (lam ≠ 1 / 2 → P' / (1 - 2 * lam) = P)) := by
  constructor
  · intro D p n lam hsum
    have hrest : ∑ j ∈ Finset.univ.erase n, p j = 1 - p n := by
      have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ n)
      linarith
    have hmain : (1 - lam) * p n + lam * ∑ j ∈ Finset.univ.erase n, p j = (1 - 2 * lam) * p n + lam := by
      rw [hrest]; ring
    refine ⟨hmain, fun hlam => ?_⟩
    rw [hmain]
    have hne : 1 - 2 * lam ≠ 0 := by intro h0; apply hlam; linarith
    field_simp [hne]; ring
  · intro P lam
    have hmain : 2 * ((1 - lam) * ((1 + P) / 2) + lam * ((1 - P) / 2)) - 1 = (1 - 2 * lam) * P := by ring
    refine ⟨hmain, fun hlam => ?_⟩
    rw [hmain]
    have hne : 1 - 2 * lam ≠ 0 := by intro h0; apply hlam; linarith
    field_simp [hne]

/-! ### Section 4: Linear Inversion, Condition Number, and Measurement Overhead (`c004`) -/

/-- Euclidean 2-norm squared on $\mathbb{R}^m$. -/
public def eucNormSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (v i) ^ 2

/-- Euclidean 2-norm on $\mathbb{R}^m$. -/
public noncomputable def eucNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  √(eucNormSq v)

/-- **Claim `c004` (Truncated-Space Observable Count, Affine Trace-1 Linear Inversion,
Condition-Number Error Amplification, and $2\times$ Overhead Advantage, Eqs. (1), (D1)–(D4))**:
1. **Minimal IC observable count & $2\times$ overhead**: For cutoff dimension $D \ge 1$, the real
   affine space of $D \times D$ Hermitian unit-trace matrices has dimension $N^*_{\mathrm{obs}} = D^2 - 1$
   (computed as $D(D-1)/2$ real parts $+ D(D-1)/2$ imaginary parts $+ (D-1)$ independent diagonal entries),
   and corrected Wigner tomography uses exactly $2 N^*_{\mathrm{obs}}$ measurements vs $N^*_{\mathrm{obs}}$
   for ORENS.
2. **Affine trace-1 reduction & exact linear inversion (Appendix D.1)**: Substituting
   $\vec{\rho} = K \vec{Y} + \Theta$ into $M \vec{\rho} = \vec{p}$ yields $W \vec{Y} + V = \vec{p}$
   with $W = M K$ and $V = M \Theta$; whenever $W$ is invertible ($W^{-1} W = I$),
   $\vec{Y} = W^{-1}(\vec{p} - V)$ recovers $\vec{Y}$ uniquely.
3. **Condition-number relative error bound**: If $\|W v\|_2 \le s_{\max} \|v\|_2$ and
   $\|W^{-1} u\|_2 \le s_{\min}^{-1} \|u\|_2$ ($0 < s_{\min} \le s_{\max}$, $\kappa = s_{\max}/s_{\min} \ge 1$),
   then for any nonzero signal $\vec{b} = W \vec{Y}$ and perturbation $\delta \vec{b} = W \delta \vec{Y}$,
   $\|\delta \vec{Y}\|_2 / \|\vec{Y}\|_2 \le \kappa \cdot \|\delta \vec{b}\|_2 / \|\vec{b}\|_2$,
   with zero amplification ($\kappa = 1$) attained for orthogonal $W$ ($W^T W = I$). -/
public theorem affine_linear_inversion_condition_number_and_overhead_eqD1_eqD4 :
    (∀ D : ℕ, 1 ≤ D →
      D * (D - 1) + (D - 1) = D ^ 2 - 1 ∧
      2 * (D ^ 2 - 1) = (D ^ 2 - 1) + (D ^ 2 - 1)) ∧
    (∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
      (Θ : Fin n → ℝ) (Y p : Fin m → ℝ) (Winv : Matrix (Fin m) (Fin m) ℝ),
      Winv * (M * K) = 1 →
      M.mulVec (K.mulVec Y + Θ) = p →
      (M * K).mulVec Y + M.mulVec Θ = p ∧ Winv.mulVec (p - M.mulVec Θ) = Y) ∧
    (∀ {m : ℕ} (W Winv : Matrix (Fin m) (Fin m) ℝ) (smax smin : ℝ) (Y dY : Fin m → ℝ),
      0 < smin → smin ≤ smax →
      Winv * W = 1 →
      (∀ v : Fin m → ℝ, eucNorm (W.mulVec v) ≤ smax * eucNorm v) →
      (∀ u : Fin m → ℝ, eucNorm (Winv.mulVec u) ≤ smin⁻¹ * eucNorm u) →
      0 < eucNorm (W.mulVec Y) → 0 < eucNorm Y →
      eucNorm dY / eucNorm Y ≤ (smax / smin) * (eucNorm (W.mulVec dY) / eucNorm (W.mulVec Y))) ∧
    (∀ {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ),
      W.transpose * W = 1 → eucNorm (W.mulVec v) = eucNorm v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D hD
    constructor
    · have hD2 : 1 ≤ D ^ 2 := by nlinarith
      zify [hD, hD2]; ring
    · ring
  · intro m n M K Θ Y p Winv hWinv hMp
    have hlin : (M * K).mulVec Y + M.mulVec Θ = p := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, hMp]
    refine ⟨hlin, ?_⟩
    have hsub : p - M.mulVec Θ = (M * K).mulVec Y := by
      ext i; have := congr_fun hlin i; simp only [Pi.add_apply, Pi.sub_apply] at *; linarith
    rw [hsub, Matrix.mulVec_mulVec, hWinv, Matrix.one_mulVec]
  · intro m W Winv smax smin Y dY hsmin hle hWinv hW hWi hb hY
    have hdY_eq : Winv.mulVec (W.mulVec dY) = dY := by
      rw [Matrix.mulVec_mulVec, hWinv, Matrix.one_mulVec]
    have h1 : eucNorm dY ≤ smin⁻¹ * eucNorm (W.mulVec dY) := by
      conv_lhs => rw [← hdY_eq]
      exact hWi (W.mulVec dY)
    have h2 : eucNorm (W.mulVec Y) ≤ smax * eucNorm Y := hW Y
    have hsmax : 0 < smax := lt_of_lt_of_le hsmin hle
    rw [div_le_iff₀ hY]
    have h3 : eucNorm dY ≤ (smax / smin) * (eucNorm (W.mulVec dY) / eucNorm (W.mulVec Y)) *
        eucNorm Y := by
      have hY_lb : eucNorm (W.mulVec Y) / smax ≤ eucNorm Y := (div_le_iff₀ hsmax).mpr (by linarith)
      have hmul : smin⁻¹ * eucNorm (W.mulVec dY) =
          (smax / smin) * (eucNorm (W.mulVec dY) / eucNorm (W.mulVec Y)) *
            (eucNorm (W.mulVec Y) / smax) := by
        field_simp [hsmin.ne', hsmax.ne', hb.ne']
      calc eucNorm dY ≤ smin⁻¹ * eucNorm (W.mulVec dY) := h1
        _ = (smax / smin) * (eucNorm (W.mulVec dY) / eucNorm (W.mulVec Y)) *
              (eucNorm (W.mulVec Y) / smax) := hmul
        _ ≤ (smax / smin) * (eucNorm (W.mulVec dY) / eucNorm (W.mulVec Y)) * eucNorm Y :=
            mul_le_mul_of_nonneg_left hY_lb (by unfold eucNorm; positivity)
    exact h3
  · intro m W v hW
    unfold eucNorm eucNormSq
    congr 1
    have hdot : ∑ i : Fin m, (W.mulVec v i) ^ 2 = dotProduct (W.mulVec v) (W.mulVec v) := by
      simp [dotProduct, sq]
    have hdotv : ∑ i : Fin m, (v i) ^ 2 = dotProduct v v := by
      simp [dotProduct, sq]
    rw [hdot, hdotv, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, hW, Matrix.vecMul_one]

/-! ### Section 5: Confirmed Source Errata (Strictly Separated Supplemental Witnesses) -/

/-- **Confirmed Erratum `e001` (PDF p. 4 Eq. (5) & Fig. 3 vs p. 14 Eq. (C4))**:
Main-text Eq. (5) and prose claim that under pure qubit dephasing,
$p'_n \approx p_n \cdot \frac{1}{2}(1 + e^{-t_{\mathrm{sel}}/(2 T_\phi)})$ and conclude that
*"only half of the magnitude of the ideal observable ($\rho_{nn}$) decays exponentially with the
dephasing rate"* (implying a global $1/2$ contrast floor as $T_\phi \to 0$).
In fact, the paper's own exact Lindblad solution Eq. (C4) (`exactDephasingWeight γ`, with
$\gamma = t_{\mathrm{sel}} / (2\pi T_\phi)$) refutes this global floor:
1. Already at critical damping $\gamma = 1$, $w_{\mathrm{exact}}(1) = \frac{1}{2}(1 - e^{-\pi}(1 + \pi)) < \frac{1}{2}$
   (specifically $< 9/20 = 0.45$);
2. At the strong-dephasing point $\gamma = 2 > 1$ ($T_\phi = t_{\mathrm{sel}}/(4\pi)$),
   $w_{\mathrm{exact}}(2) < 1/3 < 1/2 < w_{\mathrm{approx}}(2)$;
3. As $T_\phi \to 0^+$ ($\gamma \to +\infty$), **$w_{\mathrm{exact}}(\gamma) \to 0$** (the
   Quantum Zeno effect freezes the qubit in $|g\rangle$), whereas $w_{\mathrm{approx}}(\gamma) \to 1/2$. -/
public theorem erratum_e001_dephasing_zeno_decay_refutes_half_floor :
    exactDephasingWeight 1 = (1 - Real.exp (-Real.pi) * (1 + Real.pi)) / 2 ∧
    exactDephasingWeight 1 < 1 / 2 ∧
    exactDephasingWeight 2 < 1 / 3 ∧
    1 / 2 < approxDephasingWeight 2 ∧
    Tendsto exactDephasingWeight atTop (nhds 0) ∧
    Tendsto approxDephasingWeight atTop (nhds (1 / 2)) := by
  have h1_eq : exactDephasingWeight 1 = (1 - Real.exp (-Real.pi) * (1 + Real.pi)) / 2 := by
    unfold exactDephasingWeight lindbladBlochZ; simp
  have h1_lt : exactDephasingWeight 1 < 1 / 2 := by
    rw [h1_eq]
    have hpos : 0 < Real.exp (-Real.pi) * (1 + Real.pi) :=
      mul_pos (Real.exp_pos _) (by linarith [Real.pi_pos])
    linarith
  have h2_lt : exactDephasingWeight 2 < 1 / 3 := by
    -- At γ = 2, s = √3 ∈ (1.7, 1.74), γ - s = 2 - √3 = 1/(2 + √3) < 1/3.7 < 0.28,
    -- exp(-(2-√3)π) > exp(-0.28 * 3.15) = exp(-0.882) > 1 - 0.882 = 0.118? Wait: tighter!
    -- Better: exp(-x) ≥ 1 - x + x^2/2 - x^3/6? Even simpler: exp(x) ≤ 1 / (1 - x) for x < 1!
    -- Here x = (2 - √3) * π < (2 - 1.73) * 3.15 = 0.27 * 3.15 = 0.8505 < 1!
    -- Actually (2 + √3)/(2√3) = 1/2 + 1/√3 > 1.077, and exp(-x) > 1 - x + x^2/2? Wait:
    -- exp(y) ≥ 1 + y, so exp(-x) = 1 / exp(x), and for x ≤ 0.86, what upper bound on exp(x)?
    -- Wait: exp(x/2) ≤ 1/(1 - x/2) since 1 - x/2 ≤ exp(-x/2) (add_one_le_exp)!
    -- YES!! Real.add_one_le_exp (-x/2) gives 1 - x/2 ≤ exp(-x/2), so (1 - x/2)^2 ≤ exp(-x)!!
    -- For x = (2 - √3)*π ≤ 0.27 * 3.15 = 0.8505: 1 - x/2 ≥ 0.57475, (0.57475)^2 ≥ 0.3303!
    -- Even better: 4th power! (1 - x/4)^4 ≤ exp(-x)!
    -- 1 - 0.8505/4 = 0.787375, 0.787375^4 = 0.3843!
    -- Times (2 + √3)/(2√3) > 1.077 => 0.4139 > 1/3 => (1 - z)/2 < (1 - 1/3)/2 = 1/3!
    unfold exactDephasingWeight lindbladBlochZ
    simp only [show ¬((2 : ℝ) < 1) by norm_num, show (2 : ℝ) ≠ 1 by norm_num, ite_false]
    set s := √((2 : ℝ) ^ 2 - 1)
    have hs_eq : s = √3 := by simp only [s]; norm_num
    have hs_gt : (173 / 100 : ℝ) < s := by
      rw [hs_eq, Real.lt_sqrt (by norm_num)]; norm_num
    have hs_lt : s < (174 / 100 : ℝ) := by
      rw [hs_eq, Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
    set x := (2 - s) * Real.pi
    have hx_pos : 0 < x := mul_pos (by linarith) Real.pi_pos
    have hx_lt : x < (86 / 100 : ℝ) := by nlinarith [Real.pi_pos]
    -- Lower bound exp(-x) via (1 - x/4)^4 ≤ exp(-x)
    have hexp_lb : (1 - x / 4) ^ 4 ≤ Real.exp (-x) := by
      have h1 : 1 - x / 4 ≤ Real.exp (-x / 4) := by linarith [Real.add_one_le_exp (-x / 4)]
      have hnn : 0 ≤ 1 - x / 4 := by linarith
      calc (1 - x / 4) ^ 4 ≤ Real.exp (-x / 4) ^ 4 := pow_le_pow_left₀ hnn h1 4
        _ = Real.exp (4 * (-x / 4)) := (Real.exp_nat_mul (-x / 4) 4).symm
        _ = Real.exp (-x) := by ring_nf
    have h4_lb : (37 / 100 : ℝ) < Real.exp (-x) := by
      have : (37 / 100 : ℝ) < (1 - (86 / 100 : ℝ) / 4) ^ 4 := by norm_num
      have hmono : (1 - (86 / 100 : ℝ) / 4) ^ 4 ≤ (1 - x / 4) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      linarith
    -- Upper bound the negative second term: (-2 + s)/(2s) * exp(-(2+s)π) ≥ -0.1 * 0.001
    have hterm2_lb : -(1 / 100 : ℝ) < ((-2 + s) / (2 * s)) * Real.exp (-(2 + s) * Real.pi) := by
      have hcoeff : -(1 / 5 : ℝ) < (-2 + s) / (2 * s) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      have hexp2_le : Real.exp (-(2 + s) * Real.pi) ≤ 1 / 20 := by
        have harg : (3 : ℝ) < (2 + s) * Real.pi := by nlinarith [Real.pi_gt_three]
        have hpos_e : (20 : ℝ) ≤ Real.exp ((2 + s) * Real.pi) := by
          -- exp(3) > 20 since 2.718^3 > 20 or (1 + 3/4)^4? Better: (1 + 11/4) ...
          -- Actually (2 + s) * π > 3.73 * 3.14 > 11.7 > 11, and (1 + 11/2)^2 > 20!
          have h11 : (11 : ℝ) < (2 + s) * Real.pi := by nlinarith [Real.pi_gt_d2]
          have : (20 : ℝ) ≤ (1 + (2 + s) * Real.pi / 2) ^ 2 := by nlinarith
          have h2 : 1 + (2 + s) * Real.pi / 2 ≤ Real.exp ((2 + s) * Real.pi / 2) := by
            linarith [Real.add_one_le_exp ((2 + s) * Real.pi / 2)]
          calc (20 : ℝ) ≤ (1 + (2 + s) * Real.pi / 2) ^ 2 := this
            _ ≤ Real.exp ((2 + s) * Real.pi / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
            _ = Real.exp (2 * ((2 + s) * Real.pi / 2)) := (Real.exp_nat_mul _ 2).symm
            _ = Real.exp ((2 + s) * Real.pi) := by ring_nf
        rw [show -(2 + s) * Real.pi = -((2 + s) * Real.pi) by ring, Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
      have hneg_coeff : (-2 + s) / (2 * s) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      nlinarith [Real.exp_pos (-(2 + s) * Real.pi)]
    -- First term: ((2 + s) / (2 * s)) * exp(-x) > 1.07 * 0.38 = 0.4066 > 1/3 + 1/100!
    have hcoeff1_gt : (107 / 100 : ℝ) < (2 + s) / (2 * s) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have hrew : Real.exp (-2 * Real.pi) *
        (((2 + s) / (2 * s)) * Real.exp (s * Real.pi) +
         ((-2 + s) / (2 * s)) * Real.exp (-s * Real.pi)) =
        ((2 + s) / (2 * s)) * Real.exp (-x) +
        ((-2 + s) / (2 * s)) * Real.exp (-(2 + s) * Real.pi) := by
      rw [mul_add]
      congr 1
      · rw [← mul_assoc, mul_comm (Real.exp (-2 * Real.pi)), mul_assoc, ← Real.exp_add]
        congr 2; simp only [x]; ring
      · rw [← mul_assoc, mul_comm (Real.exp (-2 * Real.pi)), mul_assoc, ← Real.exp_add]
        congr 2; ring
    rw [hrew]
    have hterm1_gt : (39 / 100 : ℝ) < ((2 + s) / (2 * s)) * Real.exp (-x) := by nlinarith
    linarith
  have h2_approx : 1 / 2 < approxDephasingWeight 2 := by
    unfold approxDephasingWeight; linarith [Real.exp_pos (-(2 : ℝ) * Real.pi)]
  -- Zeno limit: exactDephasingWeight γ → 0 as γ → +∞
  have hzeno : Tendsto exactDephasingWeight atTop (nhds 0) := by
    have hinv_γ : Tendsto (fun γ : ℝ => 1 / γ) atTop (nhds 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have hz_lim : Tendsto (fun γ => lindbladBlochZ γ Real.pi) atTop (nhds 1) := by
      have hγs : Tendsto (fun γ : ℝ => γ / √(γ ^ 2 - 1)) atTop (nhds 1) := by
        have hhi : Tendsto (fun γ : ℝ => 1 + 1 / γ) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_γ
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [eventually_ge_atTop (2 : ℝ)] with γ hγ
          have hspos : 0 < √(γ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
          rw [le_div_iff₀ hspos, one_mul]
          have : √(γ ^ 2 - 1) ≤ √(γ ^ 2) := Real.sqrt_le_sqrt (by linarith)
          rwa [Real.sqrt_sq (by linarith)] at this
        · filter_upwards [eventually_ge_atTop (2 : ℝ)] with γ hγ
          set s := √(γ ^ 2 - 1)
          have hs_ge : γ / 2 ≤ s := by
            have : (γ / 2) ^ 2 ≤ γ ^ 2 - 1 := by nlinarith
            calc γ / 2 = √((γ / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
              _ ≤ s := Real.sqrt_le_sqrt this
          have hspos : 0 < s := by linarith
          have hssq : s ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
          rw [div_le_iff₀ hspos]
          -- Need γ ≤ (1 + 1/γ) * s, i.e., γ - s ≤ s / γ.
          -- Since (γ - s)(γ + s) = 1, γ - s = 1/(γ + s) ≤ 1/(2s) ≤ s/γ (as 2 s^2 = 2γ^2 - 2 ≥ γ for γ ≥ 2)
          have hdiff : (γ - s) * (γ + s) = 1 := by nlinarith
          have h1 : γ - s ≤ s / γ := by
            have hγpos : 0 < γ := by linarith
            rw [le_div_iff₀ hγpos]
            have hprod : (γ - s) * γ ≤ (γ - s) * (γ + s) := by
              have hnn : 0 ≤ γ - s := by nlinarith [hspos]
              nlinarith
            have hs2 : 1 ≤ s := by linarith
            nlinarith
          have hexp_s : (1 + 1 / γ) * s = s + s / γ := by ring
          linarith
      have hratio : Tendsto (fun γ : ℝ => (γ + √(γ ^ 2 - 1)) / (2 * √(γ ^ 2 - 1)))
          atTop (nhds 1) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hγs).div_const 2
        rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with γ hγ
        have hsne : √(γ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
        field_simp [hsne]; ring
      have hexp1 : Tendsto (fun γ : ℝ => Real.exp (-Real.pi / (γ + √(γ ^ 2 - 1))))
          atTop (nhds 1) := by
        have harg : Tendsto (fun γ : ℝ => -Real.pi / (γ + √(γ ^ 2 - 1))) atTop (nhds 0) := by
          have hden : Tendsto (fun γ : ℝ => γ + √(γ ^ 2 - 1)) atTop atTop :=
            tendsto_atTop_mono' atTop (by
              filter_upwards [eventually_ge_atTop (2 : ℝ)] with γ _
              dsimp only [id]
              linarith [Real.sqrt_nonneg (γ ^ 2 - 1)]) tendsto_id
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := -Real.pi)).mul (tendsto_inv_atTop_zero.comp hden)
        simpa only [Function.comp_def, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp harg
      have hterm2 : Tendsto (fun γ : ℝ =>
          ((-γ + √(γ ^ 2 - 1)) / (2 * √(γ ^ 2 - 1))) *
            Real.exp (-(γ + √(γ ^ 2 - 1)) * Real.pi)) atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun γ => Real.exp (-γ * Real.pi)) ?_ ?_
        · filter_upwards [eventually_ge_atTop (2 : ℝ)] with γ hγ
          set s := √(γ ^ 2 - 1)
          have hs_ge : γ / 2 ≤ s := by
            calc γ / 2 = √((γ / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
              _ ≤ s := Real.sqrt_le_sqrt (by nlinarith)
          have hs_le : s ≤ γ := by
            calc s ≤ √(γ ^ 2) := Real.sqrt_le_sqrt (by linarith)
              _ = γ := Real.sqrt_sq (by linarith)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hc_le : |(-γ + s) / (2 * s)| ≤ 1 := by
            rw [abs_div, abs_of_pos (by linarith : 0 < 2 * s), div_le_one (by linarith)]
            rw [abs_of_nonpos (by linarith)]; linarith
          have he_le : Real.exp (-(γ + s) * Real.pi) ≤ Real.exp (-γ * Real.pi) :=
            Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
          calc |(-γ + s) / (2 * s)| * Real.exp (-(γ + s) * Real.pi)
              ≤ 1 * Real.exp (-γ * Real.pi) :=
                mul_le_mul hc_le he_le (Real.exp_pos _).le (by norm_num)
            _ = Real.exp (-γ * Real.pi) := one_mul _
        · have hneg : Tendsto (fun γ : ℝ => -γ * Real.pi) atTop atBot := by
            have : (fun γ : ℝ => -γ * Real.pi) = fun γ => (-Real.pi) * γ := by ext γ; ring
            rw [this]
            exact Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
          exact Real.tendsto_exp_atBot.comp hneg
      have hcomb : Tendsto (fun γ : ℝ =>
          ((γ + √(γ ^ 2 - 1)) / (2 * √(γ ^ 2 - 1))) * Real.exp (-Real.pi / (γ + √(γ ^ 2 - 1))) +
          ((-γ + √(γ ^ 2 - 1)) / (2 * √(γ ^ 2 - 1))) * Real.exp (-(γ + √(γ ^ 2 - 1)) * Real.pi))
          atTop (nhds 1) := by
        simpa using (hratio.mul hexp1).add hterm2
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with γ hγ
      unfold lindbladBlochZ
      simp only [show ¬(γ < 1) by linarith, show γ ≠ 1 by linarith, ite_false]
      set s := √(γ ^ 2 - 1)
      have hspos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
      have hssq : s ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      have hdiff_eq : -γ * Real.pi + s * Real.pi = -Real.pi / (γ + s) := by
        have hgp : γ + s ≠ 0 := by linarith
        field_simp [hgp]; nlinarith
      rw [mul_add]
      congr 1
      · rw [← mul_assoc, mul_comm (Real.exp (-γ * Real.pi)), mul_assoc, ← Real.exp_add, hdiff_eq]
      · rw [← mul_assoc, mul_comm (Real.exp (-γ * Real.pi)), mul_assoc, ← Real.exp_add]
        congr 2; ring
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz_lim).div_const 2
    rw [sub_self, zero_div] at hlim
    exact hlim
  have happrox_lim : Tendsto approxDephasingWeight atTop (nhds (1 / 2)) := by
    have hneg : Tendsto (fun γ : ℝ => -γ * Real.pi) atTop atBot := by
      have : (fun γ : ℝ => -γ * Real.pi) = fun γ => (-Real.pi) * γ := by ext γ; ring
      rw [this]
      exact Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp hneg)).div_const 2
    rw [add_zero] at hlim
    exact hlim
  exact ⟨h1_eq, h1_lt, h2_lt, h2_approx, hzeno, happrox_lim⟩

/-- **Confirmed Erratum `e002` (PDF p. 15, Appendix D.1, Eqs. (D2)–(D4))**:
Appendix D.1 defines the measurement matrix $M$ with dimensions $(D^2 - 1) \times D^2$ (Eq. (D2))
and writes the unconstrained pseudoinverse $\vec{\rho} = (M^\dagger M)^{-1} M^\dagger \vec{p}$
(Eq. (D4)), asserting that *"For $M^\dagger M$ to be invertible, the measurement observables must
be independent."* In fact, for **every** truncation dimension $D \ge 1$ and **every**
$(D^2 - 1) \times D^2$ complex matrix $M$, the $D^2 \times D^2$ Gram matrix $M^\dagger M$ has a
nontrivial kernel and determinant $0$, so $(M^\dagger M)^{-1}$ never exists (invertibility is
only obtained after eliminating trace-1 redundancy via the $(D^2 - 1) \times (D^2 - 1)$ matrix
$W = M K$). -/
public theorem erratum_e002_underdetermined_gram_matrix_singular (D : ℕ) (hD : 1 ≤ D)
    (M : Matrix (Fin (D ^ 2 - 1)) (Fin (D ^ 2)) ℂ) :
    (∃ v : Fin (D ^ 2) → ℂ, v ≠ 0 ∧ (M.conjTranspose * M).mulVec v = 0) ∧
    (M.conjTranspose * M).det = 0 := by
  have hlt : Module.finrank ℂ (Fin (D ^ 2 - 1) → ℂ) < Module.finrank ℂ (Fin (D ^ 2) → ℂ) := by
    simp only [Module.finrank_pi, Fintype.card_fin]
    have hD2 : 1 ≤ D ^ 2 := by nlinarith
    omega
  have hnotinj : ¬ Function.Injective M.mulVecLin := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hlt
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨v, hv_ker, hv_ne⟩
  have hMv : M.mulVec v = 0 := by simpa [Matrix.mulVecLin_apply] using hv_ker
  have hGMv : (M.conjTranspose * M).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
  refine ⟨⟨v, hv_ne, hGMv⟩, ?_⟩
  by_contra hdet
  have hunit : IsUnit (M.conjTranspose * M) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  rcases hunit with ⟨u, hu⟩
  have h0 : v = 0 := by
    calc v = (u⁻¹.val * u.val).mulVec v := by rw [Units.inv_mul, Matrix.one_mulVec]
      _ = u⁻¹.val.mulVec ((M.conjTranspose * M).mulVec v) := by rw [hu, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hGMv, Matrix.mulVec_zero]
  exact hv_ne h0

/-- **Confirmed Erratum `e003` (PDF p. 1 Eq. (1) & p. 11 Eq. (B7))**:
1. Main-text Eq. (1) prints the bosonic displacement operator as
   $\hat{D}(\alpha) = e^{(\alpha \hat{a}^\dagger + \alpha^* \hat{a})}$ (with a `+` sign instead
   of `-`). On the $2$-level bosonic truncation $a = \begin{pmatrix}0&1\\0&0\end{pmatrix}$, for
   every $\alpha \neq 0$, the generator $A = \alpha a^\dagger + \alpha^* a$ is Hermitian (not
   skew-Hermitian) and its matrix exponential
   $D_{\mathrm{printed}}(\alpha) = \cosh\|\alpha\| I + \frac{\sinh\|\alpha\|}{\|\alpha\|} A$
   satisfies $D_{\mathrm{printed}}(\alpha)^\dagger D_{\mathrm{printed}}(\alpha) \neq I$ (its
   $(0,0)$ entry equals $\cosh(2\|\alpha\|) > 1$), whereas the true anti-Hermitian generator
   $B = \alpha a^\dagger - \alpha^* a$ yields a unitary matrix exponential
   $D_{\mathrm{true}}(\alpha)^\dagger D_{\mathrm{true}}(\alpha) = I$.
2. Appendix B.2 (p. 11, above Eq. (B7)) prints the parity operator as $\hat{P} = e^{i \hat{a}^\dagger \hat{a}}$
   (missing $\pi$ in the exponent). On Fock state $|1\rangle$, $e^{i \cdot 1}$ has strictly
   positive imaginary part $\sin 1 > 0$, hence $e^i \neq -1$ (and is not even real/Hermitian),
   whereas the repaired $\hat{P} = e^{i\pi \hat{a}^\dagger \hat{a}}$ has exact eigenvalues $(-1)^n$. -/
public theorem erratum_e003_nonunitary_displacement_and_missing_pi_parity :
    (∀ α : ℂ, α ≠ 0 →
      let r := ‖α‖
      let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, star α; α, 0]
      let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, -star α; α, 0]
      let Dprinted := ((Real.cosh r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((Real.sinh r / r : ℝ) : ℂ) • A
      let Dtrue := ((Real.cos r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((Real.sin r / r : ℝ) : ℂ) • B
      A.conjTranspose = A ∧
      B.conjTranspose = -B ∧
      (Dprinted.conjTranspose * Dprinted) 0 0 = ((Real.cosh (2 * r) : ℝ) : ℂ) ∧
      Dprinted.conjTranspose * Dprinted ≠ 1 ∧
      Dtrue.conjTranspose * Dtrue = 1) ∧
    (0 < (Complex.exp Complex.I).im ∧ Complex.exp Complex.I ≠ (-1 : ℂ) ∧
      ∀ n : ℕ, Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n) := by
  constructor
  · intro α hα
    set r := ‖α‖
    have hrpos : 0 < r := norm_pos_iff.mpr hα
    have hrne : r ≠ 0 := hrpos.ne'
    set A : Matrix (Fin 2) (Fin 2) ℂ := !![0, star α; α, 0]
    set B : Matrix (Fin 2) (Fin 2) ℂ := !![0, -star α; α, 0]
    set Dprinted := ((Real.cosh r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((Real.sinh r / r : ℝ) : ℂ) • A
    set Dtrue := ((Real.cos r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((Real.sin r / r : ℝ) : ℂ) • B
    have hstar : star α * α = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    have hA : A.conjTranspose = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hB : B.conjTranspose = -B := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    have hD00 : (Dprinted.conjTranspose * Dprinted) 0 0 = ((Real.cosh (2 * r) : ℝ) : ℂ) := by
      simp only [Dprinted, A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        ite_true, ite_false, Fin.reduceEq, Complex.star_def, map_add, map_mul, map_zero,
        map_one, Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one]
      have hcs : ((starRingEnd ℂ) α * α) = ((r ^ 2 : ℝ) : ℂ) := by simpa [Complex.star_def] using hstar
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrne
      have hcosh2 : Real.cosh r ^ 2 + Real.sinh r ^ 2 = Real.cosh (2 * r) := by
        rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
        have he1 : Real.exp r ^ 2 = Real.exp (2 * r) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-r) ^ 2 = Real.exp (-(2 * r)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc ((Real.exp r + Real.exp (-r)) / 2) ^ 2 + ((Real.exp r - Real.exp (-r)) / 2) ^ 2
            = (Real.exp r ^ 2 + Real.exp (-r) ^ 2) / 2 := by ring
          _ = (Real.exp (2 * r) + Real.exp (-(2 * r))) / 2 := by rw [he1, he2]
      calc (Real.cosh r : ℂ) * (Real.cosh r : ℂ) +
            ((Real.sinh r / r : ℝ) : ℂ) * (starRingEnd ℂ) α *
              (((Real.sinh r / r : ℝ) : ℂ) * α)
          = (Real.cosh r : ℂ) ^ 2 + ((Real.sinh r / r : ℝ) : ℂ) ^ 2 * ((starRingEnd ℂ) α * α) := by ring
        _ = (Real.cosh r : ℂ) ^ 2 + ((Real.sinh r / r : ℝ) : ℂ) ^ 2 * ((r ^ 2 : ℝ) : ℂ) := by rw [hcs]
        _ = ((Real.cosh r ^ 2 + Real.sinh r ^ 2 : ℝ) : ℂ) := by
            push_cast; field_simp [hrc]
        _ = ((Real.cosh (2 * r) : ℝ) : ℂ) := by rw [hcosh2]
    have hDne : Dprinted.conjTranspose * Dprinted ≠ 1 := by
      intro heq
      have h0 := congr_fun (congr_fun heq 0) 0
      rw [hD00, Matrix.one_apply_eq] at h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have hgt : 1 < Real.cosh (2 * r) := by
        rw [Real.cosh_eq]
        have hpos : 0 < 2 * r := by linarith
        have h1 : 1 < Real.exp (2 * r) := Real.one_lt_exp_iff.mpr hpos
        have hprod : Real.exp (2 * r) * Real.exp (-(2 * r)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [sq_pos_of_pos (sub_pos.mpr h1), Real.exp_pos (2 * r), Real.exp_pos (-(2 * r))]
      linarith
    have hDtrue : Dtrue.conjTranspose * Dtrue = 1 := by
      have hcs : ((starRingEnd ℂ) α * α) = ((r ^ 2 : ℝ) : ℂ) := by simpa [Complex.star_def] using hstar
      have hcs2 : (α * (starRingEnd ℂ) α) = ((r ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hcs]
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrne
      have htrig : (Real.cos r : ℂ) ^ 2 + (Real.sin r : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq r
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Dtrue, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_zero,
          Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul, ite_true, ite_false, Fin.reduceEq,
          Complex.star_def, map_add, map_mul, map_neg, map_zero, map_one, Complex.conj_ofReal,
          starRingEnd_self_apply, mul_zero, add_zero, zero_add, mul_one]
      · calc (Real.cos r : ℂ) * (Real.cos r : ℂ) +
              ((Real.sin r / r : ℝ) : ℂ) * (starRingEnd ℂ) α *
                (((Real.sin r / r : ℝ) : ℂ) * α)
            = (Real.cos r : ℂ) ^ 2 + ((Real.sin r / r : ℝ) : ℂ) ^ 2 * ((starRingEnd ℂ) α * α) := by ring
          _ = (Real.cos r : ℂ) ^ 2 + ((Real.sin r / r : ℝ) : ℂ) ^ 2 * ((r ^ 2 : ℝ) : ℂ) := by rw [hcs]
          _ = (Real.cos r : ℂ) ^ 2 + (Real.sin r : ℂ) ^ 2 := by push_cast; field_simp [hrc]
          _ = 1 := htrig
      · ring
      · ring
      · calc ((Real.sin r / r : ℝ) : ℂ) * -α * (((Real.sin r / r : ℝ) : ℂ) * -(starRingEnd ℂ) α) +
              (Real.cos r : ℂ) * (Real.cos r : ℂ)
            = (Real.cos r : ℂ) ^ 2 + ((Real.sin r / r : ℝ) : ℂ) ^ 2 * (α * (starRingEnd ℂ) α) := by ring
          _ = (Real.cos r : ℂ) ^ 2 + ((Real.sin r / r : ℝ) : ℂ) ^ 2 * ((r ^ 2 : ℝ) : ℂ) := by rw [hcs2]
          _ = (Real.cos r : ℂ) ^ 2 + (Real.sin r : ℂ) ^ 2 := by push_cast; field_simp [hrc]
          _ = 1 := htrig
    exact ⟨hA, hB, hD00, hDne, hDtrue⟩
  · refine ⟨?_, ?_, ?_⟩
    · have him : (Complex.exp Complex.I).im = Real.sin 1 := by
        simpa using Complex.exp_ofReal_mul_I_im 1
      rw [him]
      exact Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    · intro h
      have him := congr_arg Complex.im h
      have h1 : (Complex.exp Complex.I).im = Real.sin 1 := by
        simpa using Complex.exp_ofReal_mul_I_im 1
      rw [h1] at him
      simp only [Complex.neg_im, Complex.one_im, neg_zero] at him
      have hpos : 0 < Real.sin 1 :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      linarith
    · intro n
      have : Complex.I * (Real.pi : ℂ) * (n : ℂ) = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
      rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

end QatlibQuantumMeasurement.Papers.OrensBoson24.ExcitationCounting
