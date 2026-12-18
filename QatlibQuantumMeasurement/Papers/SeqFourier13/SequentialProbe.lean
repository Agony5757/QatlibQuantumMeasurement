module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.SeqFourier13.DiscreteFourier

/-!
# Sequential Measurement Tomography in Fourier-Conjugated Bases:
# Centered Spin-`S` Formalism, Continuous-Probe Integral, `d → ∞` Limit, and Errata

Extends `DiscreteFourier.lean` to cover the full analytical, asymptotic, and
resource content of Antonio Di Lorenzo, *Quantum state tomography from
sequential measurement of two variables in a single setup* (arXiv:1303.7154v1),
Eqs. (1)–(19) and Appendix.

## Main Results

1. **Centered Spin-`S` Fourier-Conjugated Bases (Eqs. (14), (15), (18), (19))**:
   With `S = (d - 1)/2`, `m(j) = j - S ∈ [-S, S]`, `A_j = m(j)/√d`, `B_j = 2π m(j)/√d`,
   we prove unitarity of the symmetric conjugate matrix `U_{jk} = (1/√d) exp(2πi m(j) m(k)/d)`,
   the exact sine-ratio Dirichlet kernel Eq. (15), exact modular translation Eq. (19)
   with parity sign `(-1)^{(d-1) r}` (with repaired `l = r_l d + μ(l)`), exact `d = 2`
   Pauli operators, impossibility of `SO(3)` rotation realizations for `d > 2`, and
   the `N`-qubit uniform-spectrum construction of `Â`.
2. **Exact Half-Integer Domain `D_a`, Repaired Eqs. (16) and (3), and Full Recovery (Eq. (4))**:
   We prove exact discrete Fourier inversion Eq. (4) on the `a`-dependent half-integer/integer
   domain `D_a` for all `d²` matrix entries, and prove the exact alias collapse
   `N_sys(a | φ) = δ_{a, φ_B} M_sys(φ_A; φ_B) + (-1)^{d-1} δ_{a, φ̄_B} M_sys(φ_A; φ̄_B)`
   (repaired Eq. (16)), which agrees with the printed formula for odd `d` and corrects
   its sign error for every even `d ≥ 2`.
3. **Continuous-Probe Bochner Integral Derivation (Eqs. (2), (5)–(13))**:
   Over `ℝ × ℝ` with Lebesgue measure, we prove convolution factorization Eq. (9)
   `Z(φ) = z₀(φ) Z_int(φ)` via Fubini and translation invariance, derive Eq. (11)
   and repaired Eq. (12) from Eq. (10), and recover repaired Eq. (3) and exact single-setup
   reconstruction of every entry `ρ_{j', j''}`.
4. **Asymptotic `d → ∞` Limit & Single-Setup Resource Bound**:
   We prove the uniform density-matrix bound `‖M_sys(φ_A; a)‖ ≤ 1`, show `|φ̄_B(d)| → ∞`
   as `d → ∞` for fixed `φ_B ≠ 0`, and prove that the aliased term vanishes as `d → ∞`
   for every decaying probe Moyal function (instantiated explicitly for Gaussian probes).
5. **Confirmed Source Errata (`e001`–`e003`)**:
   - `e001` (`counterexample`): Eq. (16) and Eq. (3) omit the parity sign `(-1)^{d-1}` on
     the aliased term, failing for every even dimension `d ≥ 2` (witnessed at `d = 2`).
   - `e002` (`typo`): Eq. (12) prints `Z_int(φ) = z₀(φ) ∑_a M_pr N_sys`, duplicating `z₀(φ)`
     already factored out in Eq. (9).
   - `e003` (`typo`): Appendix p. 9 prints `B̂ = -√2 π σ_y` for `d = 2` (factor of 2 too
     large; exact operator is `-(π/√2) σ_y`) and prints `l = r_l + μ(l)` missing `d`.
-/

namespace QatlibQuantumMeasurement.Papers.SeqFourier13

@[expose] public section

noncomputable section

/-! ### Section 1: Centered Spin-`S` Bases, Dirichlet Kernel Eq. (15), and Modular Shift Eq. (19) -/

/-- Spin parameter `S = (d - 1) / 2` for a `d`-dimensional Hilbert space (`d = 2 S + 1`). -/
public def spinS (d : ℕ) : ℝ := ((d : ℝ) - 1) / 2

/-- Centered integer/half-integer index `m(j) = j - (d - 1) / 2 ∈ [-S, S]`. -/
public def centeredIndex (d : ℕ) (j : Fin d) : ℝ := (j.1 : ℝ) - spinS d

/-- Eigenvalue `A_j = m(j) / √d` of the observable `Â` (Appendix, PDF p. 8). -/
public def eigA (d : ℕ) (j : Fin d) : ℝ := centeredIndex d j / Real.sqrt (d : ℝ)

/-- Eigenvalue `B_j = 2 π m(j) / √d` of the Fourier-conjugated observable `B̂` (PDF p. 8). -/
public def eigB (d : ℕ) (j : Fin d) : ℝ := 2 * Real.pi * centeredIndex d j / Real.sqrt (d : ℝ)

/-- Eq. (14) & Eq. (18): Symmetric centered Fourier-conjugate unitary matrix
`U_{j, k} = (1 / √d) exp(2 π i m(j) m(k) / d) = (1 / √d) exp(i A_j B_k)`. -/
public def centeredFourierMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j k =>
    ((Real.sqrt (d : ℝ) : ℂ)⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * ((centeredIndex d j * centeredIndex d k : ℝ) : ℂ) / (d : ℂ))

/-- Eq. (14): The matrix element `⟨A_j | B_k⟩` equals `(1 / √d) exp(i B_k A_j)`. -/
public theorem centeredFourierMatrix_eq_exp_BA {d : ℕ} (hd : 0 < d) (j k : Fin d) :
    centeredFourierMatrix d j k =
      ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * Complex.exp (Complex.I * ((eigB d k * eigA d j : ℝ) : ℂ)) := by
  unfold centeredFourierMatrix eigB eigA
  simp only [Matrix.of_apply]
  congr 2
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
  have hreal : (2 * Real.pi * centeredIndex d k / Real.sqrt (d : ℝ)) *
      (centeredIndex d j / Real.sqrt (d : ℝ)) =
      2 * Real.pi * (centeredIndex d j * centeredIndex d k) / (d : ℝ) := by
    have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    field_simp [hs_ne, hd_ne]
    rw [sq, hsq]
    ring
  rw [hreal]
  push_cast
  ring

private theorem exp_neg_pi_mul_int (m : ℤ) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * (m : ℂ)) = (-1 : ℂ) ^ m.natAbs := by
  have hbase : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hneg : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    have h1 : Complex.exp (-(Real.pi : ℂ) * Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hbase] at h1
    linear_combination -h1
  set k := m.natAbs with hk
  rcases Int.natAbs_eq m with hm | hm
  · rw [← hk] at hm
    rw [hm]
    push_cast
    have hexp : -(Real.pi : ℂ) * Complex.I * (k : ℂ) =
        (k : ℂ) * (-(Real.pi : ℂ) * Complex.I) := by ring
    rw [hexp, Complex.exp_nat_mul, hneg]
  · rw [← hk] at hm
    rw [hm]
    push_cast
    have hexp : -(Real.pi : ℂ) * Complex.I * -(k : ℂ) =
        (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
    rw [hexp, Complex.exp_nat_mul, hbase]

/-- Exact centered Dirichlet-kernel sum over `m(j) = j - (d - 1)/2` for integer frequency `k : ℤ`:
`(1 / d) ∑_{j : Fin d} exp(2 π i k m(j) / d) = (-1)^{|k / d| · (d - 1)}` if `d ∣ k`, and `0` otherwise.
Note the crucial parity factor `(-1)^{d - 1}` whenever `k = ± d` in even dimension `d`. -/
public theorem centered_dirichlet_sum {d : ℕ} (hd : 0 < d) (k : ℤ) :
    ((d : ℂ)⁻¹) * ∑ j : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * centeredIndex d j : ℝ) : ℂ) / (d : ℂ)) =
      if (d : ℤ) ∣ k then (-1 : ℂ) ^ ((k / (d : ℤ)).natAbs * (d - 1)) else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  -- Factor out exp(-2 π i k S / d)
  let phase : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (spinS d : ℂ)) / (d : ℂ))
  have hfactor : ∀ j : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * centeredIndex d j : ℝ) : ℂ) / (d : ℂ)) =
        phase * fourierPhase d ((j.1 : ℤ) * k) := by
    intro j
    dsimp only [phase]
    unfold fourierPhase centeredIndex
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hfactor, ← Finset.mul_sum]
  have hcomm : ((d : ℂ)⁻¹) * (phase * ∑ j : Fin d, fourierPhase d ((j.1 : ℤ) * k)) =
      phase * (((d : ℂ)⁻¹) * ∑ j : Fin d, fourierPhase d ((j.1 : ℤ) * k)) := by ring
  rw [hcomm, dirichlet_sum hd k]
  split_ifs with hdiv
  · rw [mul_one]
    rcases hdiv with ⟨q, hq⟩
    have hq_div : k / (d : ℤ) = q := by
      rw [hq, Int.mul_ediv_cancel_left q (by omega)]
    rw [hq_div]
    dsimp only [phase, spinS]
    have hqC : (k : ℂ) = (d : ℂ) * (q : ℂ) := by exact_mod_cast hq
    have hd1 : ((d : ℝ) - 1 : ℝ) = ((d - 1 : ℕ) : ℝ) := by
      have : 1 ≤ d := hd
      rw [Nat.cast_sub this, Nat.cast_one]
    have hexp : -(2 * Real.pi * Complex.I * (k : ℂ) * (((d : ℝ) - 1) / 2 : ℂ)) / (d : ℂ) =
        -(Real.pi : ℂ) * Complex.I * ((q * ((d - 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
      rw [hqC]
      have hd1C : (((d : ℝ) - 1 : ℝ) : ℂ) = (((d - 1 : ℕ) : ℕ) : ℂ) := by exact_mod_cast hd1
      push_cast
      have : (d : ℂ) - 1 = ((d - 1 : ℕ) : ℂ) := by simpa using hd1C
      rw [this]
      field_simp [hdC]
    rw [show (((((d : ℝ) - 1) / 2 : ℝ) : ℂ)) = (((d : ℝ) - 1) / 2 : ℂ) by push_cast; ring]
    rw [hexp, exp_neg_pi_mul_int]
    have hnat : (q * ((d - 1 : ℕ) : ℤ)).natAbs = q.natAbs * (d - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [hnat]
  · rw [mul_zero]

/-- Specialization of `centered_dirichlet_sum` to indices `j, l : Fin d`:
`(1 / d) ∑_{b : Fin d} exp(2 π i (j - l) m(b) / d) = δ_{j, l}`. -/
public theorem centered_dirichlet_fin {d : ℕ} (hd : 0 < d) (j l : Fin d) :
    ((d : ℂ)⁻¹) * ∑ b : Fin d,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((j.1 : ℤ) - (l.1 : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) =
      if j = l then 1 else 0 := by
  have h := centered_dirichlet_sum hd ((j.1 : ℤ) - (l.1 : ℤ))
  have hcast : (((((j.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) : ℂ)) = ((((j.1 : ℤ) - (l.1 : ℤ) : ℝ) : ℂ)) := by
    push_cast; rfl
  have hiff : (d : ℤ) ∣ ((j.1 : ℤ) - (l.1 : ℤ)) ↔ j = l := by
    constructor
    · rintro ⟨m, hm⟩
      have hj : (j.1 : ℤ) < (d : ℤ) := by exact_mod_cast j.2
      have hl : (l.1 : ℤ) < (d : ℤ) := by exact_mod_cast l.2
      have hm0 : m = 0 := by nlinarith
      rw [hm0, mul_zero] at hm
      exact Fin.ext (by omega)
    · rintro rfl; simp
  have heq_sum : ∑ b : Fin d,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((j.1 : ℤ) - (l.1 : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) =
      ∑ b : Fin d,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((((j.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ)) / (d : ℂ)) := by
    refine Finset.sum_congr rfl fun b _ => ?_; push_cast; rfl
  rw [heq_sum, h]
  by_cases hjl : j = l
  · subst hjl; simp
  · have hnd : ¬ ((d : ℤ) ∣ ((j.1 : ℤ) - (l.1 : ℤ))) := fun hdvd => hjl (hiff.mp hdvd)
    simp [hjl, hnd]

/-- Eq. (18): Left unitarity `U† U = 1` of the centered Fourier-conjugate basis matrix. -/
public theorem centeredFourierMatrix_conjTranspose_mul {d : ℕ} (hd : 0 < d) :
    (centeredFourierMatrix d).conjTranspose * centeredFourierMatrix d = 1 := by
  ext a c
  have hsqrt : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = ((d : ℂ)⁻¹) := by
    have h : ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) = ((d : ℝ)⁻¹) := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    have hC : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast h
    simpa [Complex.ofReal_inv, Complex.ofReal_natCast] using hC
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, centeredFourierMatrix, Matrix.of_apply,
    Matrix.one_apply, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  have hterm : ∀ b : Fin d,
      (↑√↑d)⁻¹ *
          Complex.exp ((starRingEnd ℂ) (2 * ↑Real.pi * Complex.I *
            ↑(centeredIndex d b * centeredIndex d a) / ↑d)) *
        ((↑√↑d)⁻¹ *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            ↑(centeredIndex d b * centeredIndex d c) / ↑d)) =
      ((d : ℂ)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((c.1 : ℤ) - (a.1 : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) := by
    intro b
    have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I *
        ↑(centeredIndex d b * centeredIndex d a) / ↑d) =
        -(2 * ↑Real.pi * Complex.I * ↑(centeredIndex d b * centeredIndex d a) / ↑d) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj]
    calc (↑√↑d)⁻¹ * Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑(centeredIndex d b * centeredIndex d a) / ↑d)) *
            ((↑√↑d)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(centeredIndex d b * centeredIndex d c) / ↑d))
        = ((↑√↑d)⁻¹ * (↑√↑d)⁻¹) *
            (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑(centeredIndex d b * centeredIndex d a) / ↑d)) *
             Complex.exp (2 * ↑Real.pi * Complex.I * ↑(centeredIndex d b * centeredIndex d c) / ↑d)) := by ring
      _ = ((d : ℂ)⁻¹) *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑(centeredIndex d b * centeredIndex d a) / ↑d) +
              2 * ↑Real.pi * Complex.I * ↑(centeredIndex d b * centeredIndex d c) / ↑d) := by
            rw [hsqrt, ← Complex.exp_add]
      _ = ((d : ℂ)⁻¹) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((c.1 : ℤ) - (a.1 : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) := by
            congr 2
            have hdiff : centeredIndex d c - centeredIndex d a = ((c.1 : ℤ) - (a.1 : ℤ) : ℝ) := by
              unfold centeredIndex; push_cast; ring
            have hmul : centeredIndex d b * centeredIndex d c - centeredIndex d b * centeredIndex d a =
                ((c.1 : ℤ) - (a.1 : ℤ) : ℝ) * centeredIndex d b := by
              linear_combination centeredIndex d b * hdiff
            have hmulC : ((centeredIndex d b * centeredIndex d c : ℝ) : ℂ) -
                ((centeredIndex d b * centeredIndex d a : ℝ) : ℂ) =
                ((((c.1 : ℤ) - (a.1 : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) := by
              exact_mod_cast hmul
            rw [← hmulC]; ring
  rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.mul_sum, centered_dirichlet_fin hd c a]
  simp [eq_comm]

/-- Eq. (18): Right unitarity `U U† = 1` of the centered Fourier-conjugate basis matrix. -/
public theorem centeredFourierMatrix_mul_conjTranspose {d : ℕ} (hd : 0 < d) :
    centeredFourierMatrix d * (centeredFourierMatrix d).conjTranspose = 1 := by
  have hsymm : (centeredFourierMatrix d).transpose = centeredFourierMatrix d := by
    ext a b; simp [centeredFourierMatrix, mul_comm]
  have hsymmH : (centeredFourierMatrix d).conjTranspose.transpose =
      (centeredFourierMatrix d).conjTranspose := by
    ext a b; simp [centeredFourierMatrix, Matrix.conjTranspose_apply, mul_comm]
  have ht := congrArg Matrix.transpose (centeredFourierMatrix_conjTranspose_mul hd)
  rw [Matrix.transpose_mul, Matrix.transpose_one, hsymm, hsymmH] at ht
  exact ht

/-- Eq. (15): Exact trigonometric Dirichlet-kernel closed form over `B = 2 π m / √d` (`m ∈ [-S, S]`):
`(1 / d) ∑_B exp(i Δ B) = sin(π Δ √d) / (d sin(π Δ / √d))` whenever `sin(π Δ / √d) ≠ 0`. -/
public theorem centered_dirichlet_sine_ratio {d : ℕ} (hd : 0 < d) (Δ : ℝ)
    (hsin : Real.sin (Real.pi * Δ / Real.sqrt (d : ℝ)) ≠ 0) :
    ((d : ℂ)⁻¹) * ∑ b : Fin d, Complex.exp (Complex.I * ((Δ * eigB d b : ℝ) : ℂ)) =
      ((Real.sin (Real.pi * Δ * Real.sqrt (d : ℝ)) /
        ((d : ℝ) * Real.sin (Real.pi * Δ / Real.sqrt (d : ℝ))) : ℝ) : ℂ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  let θ : ℝ := Real.pi * Δ / Real.sqrt (d : ℝ)
  have hsinC : Complex.sin (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin
  have h2i_ne : (2 : ℂ) * Complex.I * Complex.sin (θ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsinC
  have h2i_sin : ∀ x : ℝ, (2 : ℂ) * Complex.I * Complex.sin (x : ℂ) =
      Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-(Complex.I * (x : ℂ))) := by
    intro x
    rw [Complex.sin]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have he1 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := mul_comm _ _
    have he2 : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
    rw [he1, he2]
    field_simp [hI]
    linear_combination (Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (Complex.I * (x : ℂ))) * Complex.I_sq
  -- Telescope: (e^{iθ} - e^{-iθ}) ∑_{j=0}^{d-1} e^{i (2j - (d-1)) θ} = e^{i d θ} - e^{-i d θ}
  have htele :
      ((2 : ℂ) * Complex.I * Complex.sin (θ : ℂ)) *
        ∑ b : Fin d, Complex.exp (Complex.I * ((Δ * eigB d b : ℝ) : ℂ)) =
      (2 : ℂ) * Complex.I * Complex.sin (((d : ℝ) * θ : ℝ) : ℂ) := by
    rw [h2i_sin θ, h2i_sin ((d : ℝ) * θ)]
    have harg : ∀ j : ℕ,
        Complex.exp (Complex.I * ((Δ * (2 * Real.pi * ((j : ℝ) - spinS d) / Real.sqrt (d : ℝ)) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((2 * (j : ℝ) - ((d : ℝ) - 1)) * θ : ℝ) : ℂ)) := by
      intro j; congr 1; unfold spinS; dsimp only [θ]; push_cast; ring
    unfold eigB centeredIndex
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      Complex.exp (Complex.I * ((Δ * (2 * Real.pi * ((j : ℝ) - spinS d) / Real.sqrt (d : ℝ)) : ℝ) : ℂ)))]
    simp_rw [harg, Finset.mul_sum]
    have hterm : ∀ j : ℕ,
        (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) *
          Complex.exp (Complex.I * (((2 * (j : ℝ) - ((d : ℝ) - 1)) * θ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((2 * ((j + 1 : ℕ) : ℝ) - (d : ℝ)) * θ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (((2 * (j : ℝ) - (d : ℝ)) * θ : ℝ) : ℂ)) := by
      intro j
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1 <;> congr 1 <;> (push_cast; ring)
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun j : ℕ =>
      Complex.exp (Complex.I * (((2 * (j : ℝ) - (d : ℝ)) * θ : ℝ) : ℂ))) d]
    congr 1 <;> congr 1 <;> (push_cast; ring)
  have hd_theta : (d : ℝ) * θ = Real.pi * Δ * Real.sqrt (d : ℝ) := by
    dsimp only [θ]
    have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
    field_simp [hs_ne]
    rw [sq, hsq]
    ring
  have hcancel :
      ∑ b : Fin d, Complex.exp (Complex.I * ((Δ * eigB d b : ℝ) : ℂ)) =
        Complex.sin (((d : ℝ) * θ : ℝ) : ℂ) / Complex.sin (θ : ℂ) := by
    rw [eq_div_iff hsinC]
    have hmul := htele
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    apply mul_left_cancel₀ h2i
    linear_combination hmul
  rw [hcancel, hd_theta]
  have hsinC' : Complex.sin ((Real.pi : ℂ) * (Δ : ℂ) / (Real.sqrt (d : ℝ) : ℂ)) ≠ 0 := by
    simpa [θ] using hsinC
  dsimp only [θ]
  push_cast
  field_simp [hdC, hsinC']

/-! ### Section 2: Centered Moyal Transform on `D_a`, Repaired Eq. (16), and Eq. (4) Inversion -/

/-- Eq. (1): Exact discrete Moyal quasicharacteristic function on the `a`-dependent
integer/half-integer domain `D_a = { (j', j'') | j' - j'' = n }` (PDF pp. 4, 7):
`M_sys(φ_A; n/√d) = ∑_{j' - j'' = n} exp(i φ_A (A_{j'} + A_{j''})/2) ρ_{j', j''}`. -/
public def centeredMoyal (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (φA : ℝ) (n : ℤ) : ℂ :=
  ∑ p : Fin d × Fin d,
    if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then
      Complex.exp (Complex.I * ((φA * ((eigA d p.1 + eigA d p.2) / 2) : ℝ) : ℂ)) * ρ p.1 p.2
    else 0

/-- Eq. (4): Exact discrete inverse Moyal Fourier transform recovering every density-matrix
entry `⟨A + a/2 | ρ | A - a/2⟩ = ρ_{j', j''}` on the half-integer/integer domain `D_a`. -/
public theorem invCenteredMoyal_centeredMoyal {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (j' j'' : Fin d) :
    ((d : ℂ)⁻¹) * ∑ nA : Fin d,
        Complex.exp (-Complex.I *
          (((2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ)) *
            ((eigA d j' + eigA d j'') / 2) : ℝ) : ℂ)) *
        centeredMoyal d ρ (2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ))
          ((j'.1 : ℤ) - (j''.1 : ℤ)) =
      ρ j' j'' := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
  have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  unfold centeredMoyal
  have hswap :
      ∑ nA : Fin d,
        Complex.exp (-Complex.I *
          (((2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ)) *
            ((eigA d j' + eigA d j'') / 2) : ℝ) : ℂ)) *
        ∑ p : Fin d × Fin d,
          (if (p.1.1 : ℤ) - (p.2.1 : ℤ) = (j'.1 : ℤ) - (j''.1 : ℤ) then
            Complex.exp (Complex.I *
              (((2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ)) *
                ((eigA d p.1 + eigA d p.2) / 2) : ℝ) : ℂ)) * ρ p.1 p.2
          else 0) =
      ∑ p : Fin d × Fin d,
        if (p.1.1 : ℤ) - (p.2.1 : ℤ) = (j'.1 : ℤ) - (j''.1 : ℤ) then
          (∑ nA : Fin d, fourierPhase d ((nA.1 : ℤ) * ((p.1.1 : ℤ) - (j'.1 : ℤ)))) * ρ p.1 p.2
        else 0 := by
    calc _ = ∑ nA : Fin d, ∑ p : Fin d × Fin d,
            if (p.1.1 : ℤ) - (p.2.1 : ℤ) = (j'.1 : ℤ) - (j''.1 : ℤ) then
              (Complex.exp (-Complex.I *
                (((2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ)) *
                  ((eigA d j' + eigA d j'') / 2) : ℝ) : ℂ)) *
               Complex.exp (Complex.I *
                (((2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ)) *
                  ((eigA d p.1 + eigA d p.2) / 2) : ℝ) : ℂ))) * ρ p.1 p.2
            else 0 := by
          refine Finset.sum_congr rfl fun nA _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> ring
      _ = ∑ p : Fin d × Fin d, ∑ nA : Fin d,
            if (p.1.1 : ℤ) - (p.2.1 : ℤ) = (j'.1 : ℤ) - (j''.1 : ℤ) then
              fourierPhase d ((nA.1 : ℤ) * ((p.1.1 : ℤ) - (j'.1 : ℤ))) * ρ p.1 p.2
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun nA _ => ?_
          split_ifs with hdiff
          · congr 1
            rw [← Complex.exp_add]
            unfold fourierPhase
            congr 1
            have hmid : (eigA d p.1 + eigA d p.2) / 2 - (eigA d j' + eigA d j'') / 2 =
                ((p.1.1 : ℤ) - (j'.1 : ℤ) : ℝ) / Real.sqrt (d : ℝ) := by
              unfold eigA centeredIndex
              have hp2 : (p.2.1 : ℝ) - (j''.1 : ℝ) = (p.1.1 : ℝ) - (j'.1 : ℝ) := by
                have hZ : (p.2.1 : ℤ) - (j''.1 : ℤ) = (p.1.1 : ℤ) - (j'.1 : ℤ) := by omega
                exact_mod_cast hZ
              push_cast
              field_simp [hs_ne]
              linarith
            have hreal : (2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ)) *
                ((eigA d p.1 + eigA d p.2) / 2 - (eigA d j' + eigA d j'') / 2) =
                2 * Real.pi * ((nA.1 : ℝ) * ((p.1.1 : ℤ) - (j'.1 : ℤ) : ℝ)) / (d : ℝ) := by
              rw [hmid]
              field_simp [hs_ne, hd_ne]
              rw [sq, hsq]
              ring
            have hC : -Complex.I * (((2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ)) *
                ((eigA d j' + eigA d j'') / 2) : ℝ) : ℂ) +
                Complex.I * (((2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ)) *
                ((eigA d p.1 + eigA d p.2) / 2) : ℝ) : ℂ) =
                Complex.I * (((2 * Real.pi * (nA.1 : ℝ) / Real.sqrt (d : ℝ)) *
                ((eigA d p.1 + eigA d p.2) / 2 - (eigA d j' + eigA d j'') / 2) : ℝ) : ℂ) := by
              push_cast; ring
            rw [hC, hreal]
            push_cast
            ring
          · rfl
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs
          · rw [← Finset.sum_mul]
          · simp
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ p : Fin d × Fin d,
      ((d : ℂ)⁻¹) *
        (if (p.1.1 : ℤ) - (p.2.1 : ℤ) = (j'.1 : ℤ) - (j''.1 : ℤ) then
          (∑ nA : Fin d, fourierPhase d ((nA.1 : ℤ) * ((p.1.1 : ℤ) - (j'.1 : ℤ)))) * ρ p.1 p.2
        else 0) =
      if p = (j', j'') then ρ j' j'' else 0 := by
    rintro ⟨p1, p2⟩
    by_cases hpeq : (p1, p2) = (j', j'')
    · rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      rw [← mul_assoc, dirichlet_fin hd p1 p1]
      simp
    · simp only [hpeq, ↓reduceIte]
      split_ifs with hdiff
      · have hne1 : p1 ≠ j' := by
          intro h1
          apply hpeq
          have hv : p1.1 = j'.1 := congrArg Fin.val h1
          have h2 : p2 = j'' := Fin.ext (by omega)
          exact Prod.ext h1 h2
        rw [← mul_assoc, dirichlet_fin hd p1 j']
        simp [hne1]
      · simp
  rw [Finset.sum_congr rfl (fun p _ => hterm p)]
  simp

/-- Eq. (13): The auxiliary system factor `N_sys(a | φ)` computed directly from the
centered Fourier-conjugate matrix Eq. (14) and `exp(i φ_B B̂)`:
`N_sys(n/√d | φ) = ∑_{j' - j'' = n} e^{i φ_A (A_{j'} + A_{j''})/2} ⟨j'' | e^{i φ_B B̂} | j'⟩ ρ_{j', j''}`. -/
public def centeredNsys (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (φA φB : ℝ) (n : ℤ) : ℂ :=
  ∑ p : Fin d × Fin d,
    if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then
      Complex.exp (Complex.I * ((φA * ((eigA d p.1 + eigA d p.2) / 2) : ℝ) : ℂ)) *
        (∑ b : Fin d, Complex.exp (Complex.I * ((φB * eigB d b : ℝ) : ℂ)) *
          centeredFourierMatrix d p.2 b * starRingEnd ℂ (centeredFourierMatrix d p.1 b)) *
        ρ p.1 p.2
    else 0

/-- Eq. (15) exact factorization of `N_sys` into the centered Dirichlet kernel times `M_sys`:
`N_sys(n/√d | φ) = ((1/d) ∑_b exp(i (φ_B - n/√d) B_b)) · M_sys(φ_A; n/√d)`. -/
public theorem centeredNsys_eq_kernel_mul_moyal {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (φA φB : ℝ) (n : ℤ) :
    centeredNsys d ρ φA φB n =
      (((d : ℂ)⁻¹) * ∑ b : Fin d,
        Complex.exp (Complex.I * (((φB - (n : ℝ) / Real.sqrt (d : ℝ)) * eigB d b : ℝ) : ℂ))) *
      centeredMoyal d ρ φA n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = ((d : ℂ)⁻¹) := by
    have h : ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) = ((d : ℝ)⁻¹) := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hd_pos)]
    have hC : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast h
    simpa [Complex.ofReal_inv, Complex.ofReal_natCast] using hC
  unfold centeredNsys centeredMoyal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hdiff
  · have hmat : ∑ b : Fin d, Complex.exp (Complex.I * ((φB * eigB d b : ℝ) : ℂ)) *
        centeredFourierMatrix d p.2 b * starRingEnd ℂ (centeredFourierMatrix d p.1 b) =
        ((d : ℂ)⁻¹) * ∑ b : Fin d,
          Complex.exp (Complex.I * (((φB - (n : ℝ) / Real.sqrt (d : ℝ)) * eigB d b : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [centeredFourierMatrix_eq_exp_BA hd p.2 b, centeredFourierMatrix_eq_exp_BA hd p.1 b]
      rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (Complex.I * ((eigB d b * eigA d p.1 : ℝ) : ℂ)) =
          -(Complex.I * ((eigB d b * eigA d p.1 : ℝ) : ℂ)) := by
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [hconj]
      have ha_diff : eigA d p.2 - eigA d p.1 = -((n : ℝ) / Real.sqrt (d : ℝ)) := by
        unfold eigA centeredIndex
        have hZ : (p.2.1 : ℝ) - (p.1.1 : ℝ) = -(n : ℝ) := by
          have : (p.2.1 : ℤ) - (p.1.1 : ℤ) = -n := by omega
          exact_mod_cast this
        have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
        field_simp [hs_ne]
        linarith
      calc Complex.exp (Complex.I * ((φB * eigB d b : ℝ) : ℂ)) *
              (((Real.sqrt (d : ℝ) : ℂ)⁻¹) * Complex.exp (Complex.I * ((eigB d b * eigA d p.2 : ℝ) : ℂ))) *
              (((Real.sqrt (d : ℝ) : ℂ)⁻¹) * Complex.exp (-(Complex.I * ((eigB d b * eigA d p.1 : ℝ) : ℂ))))
          = (((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹)) *
              (Complex.exp (Complex.I * ((φB * eigB d b : ℝ) : ℂ)) *
               Complex.exp (Complex.I * ((eigB d b * eigA d p.2 : ℝ) : ℂ)) *
               Complex.exp (-(Complex.I * ((eigB d b * eigA d p.1 : ℝ) : ℂ)))) := by ring
        _ = ((d : ℂ)⁻¹) *
              Complex.exp (Complex.I * ((φB * eigB d b : ℝ) : ℂ) +
                Complex.I * ((eigB d b * eigA d p.2 : ℝ) : ℂ) +
                -(Complex.I * ((eigB d b * eigA d p.1 : ℝ) : ℂ))) := by
              rw [hsqrt, ← Complex.exp_add, ← Complex.exp_add]
        _ = ((d : ℂ)⁻¹) *
              Complex.exp (Complex.I * (((φB - (n : ℝ) / Real.sqrt (d : ℝ)) * eigB d b : ℝ) : ℂ)) := by
              congr 2
              have hr : φB * eigB d b + eigB d b * eigA d p.2 - eigB d b * eigA d p.1 =
                  (φB - (n : ℝ) / Real.sqrt (d : ℝ)) * eigB d b := by
                linear_combination eigB d b * ha_diff
              have hC : Complex.I * ((φB * eigB d b : ℝ) : ℂ) +
                  Complex.I * ((eigB d b * eigA d p.2 : ℝ) : ℂ) +
                  -(Complex.I * ((eigB d b * eigA d p.1 : ℝ) : ℂ)) =
                  Complex.I * (((φB * eigB d b + eigB d b * eigA d p.2 - eigB d b * eigA d p.1 : ℝ) : ℂ)) := by
                push_cast; ring
              rw [hC, hr]
    rw [hmat]; ring
  · simp

/-- Repaired Eq. (16): Exact discrete alias collapse for ALL dimensions `d ≥ 1`,
including the parity sign `(-1)^{d - 1}` on the aliased term `n = aliasPartner d nB`
(which equals `+1` for odd `d` and `-1` for even `d`). -/
public theorem centeredNsys_discrete_exact {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (φA : ℝ) {nB n : ℤ}
    (hnB_ne : nB ≠ 0)
    (hnB_lo : 1 - (d : ℤ) ≤ nB) (hnB_hi : nB ≤ (d : ℤ) - 1)
    (hn_lo : 1 - (d : ℤ) ≤ n) (hn_hi : n ≤ (d : ℤ) - 1) :
    centeredNsys d ρ φA ((nB : ℝ) / Real.sqrt (d : ℝ)) n =
      (if n = nB then centeredMoyal d ρ φA nB else 0) +
      (if n = aliasPartner d nB then
        (-1 : ℂ) ^ (d - 1) * centeredMoyal d ρ φA (aliasPartner d nB)
      else 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
  have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  rw [centeredNsys_eq_kernel_mul_moyal hd]
  have hker :
      ((d : ℂ)⁻¹) * ∑ b : Fin d,
          Complex.exp (Complex.I * ((((nB : ℝ) / Real.sqrt (d : ℝ) - (n : ℝ) / Real.sqrt (d : ℝ)) *
            eigB d b : ℝ) : ℂ)) =
        ((d : ℂ)⁻¹) * ∑ b : Fin d,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((nB - n : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) := by
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    unfold eigB
    have hreal : ((nB : ℝ) / Real.sqrt (d : ℝ) - (n : ℝ) / Real.sqrt (d : ℝ)) *
        (2 * Real.pi * centeredIndex d b / Real.sqrt (d : ℝ)) =
        2 * Real.pi * (((nB - n : ℤ) : ℝ) * centeredIndex d b) / (d : ℝ) := by
      push_cast
      field_simp [hs_ne, hd_ne]
      rw [sq, hsq]
      ring
    rw [hreal]; push_cast; ring
  rw [hker, centered_dirichlet_sum hd (nB - n)]
  have hne_alias : nB ≠ aliasPartner d nB := by
    unfold aliasPartner
    split_ifs <;> omega
  have hiff := dvd_sub_iff_eq_or_aliasPartner hd hnB_lo hnB_hi hn_lo hn_hi
  by_cases h1 : n = nB
  · subst h1
    simp [hne_alias]
  · by_cases h2 : n = aliasPartner d nB
    · subst h2
      have hdiv : (d : ℤ) ∣ (nB - aliasPartner d nB) := hiff.mpr (Or.inr rfl)
      have hquot : (nB - aliasPartner d nB) / (d : ℤ) = if 0 < nB then 1 else -1 := by
        unfold aliasPartner
        split_ifs with hpos
        · have : nB - (nB - (d : ℤ)) = (d : ℤ) := by ring
          rw [this, Int.ediv_self (by omega)]
        · have : nB - (nB + (d : ℤ)) = -(d : ℤ) := by ring
          rw [this, Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self (by omega)]
      have hnat1 : ((nB - aliasPartner d nB) / (d : ℤ)).natAbs = 1 := by
        rw [hquot]; split_ifs <;> rfl
      simp [h1, hdiv, hnat1]
    · have hnd : ¬ ((d : ℤ) ∣ (nB - n)) := fun hdvd => by
        rcases hiff.mp hdvd with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
      simp [h1, h2, hnd]

/-- Eq. (17): Single-term collapse at `φ_B = 0` for all `d ≥ 1` and `n ∈ [1 - d, d - 1]`. -/
public theorem centeredNsys_zero_exact {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (φA : ℝ) {n : ℤ}
    (hn_lo : 1 - (d : ℤ) ≤ n) (hn_hi : n ≤ (d : ℤ) - 1) :
    centeredNsys d ρ φA 0 n = if n = 0 then centeredMoyal d ρ φA 0 else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
  have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  rw [centeredNsys_eq_kernel_mul_moyal hd]
  have hker :
      ((d : ℂ)⁻¹) * ∑ b : Fin d,
          Complex.exp (Complex.I * (((0 - (n : ℝ) / Real.sqrt (d : ℝ)) * eigB d b : ℝ) : ℂ)) =
        ((d : ℂ)⁻¹) * ∑ b : Fin d,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((-n : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) := by
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    unfold eigB
    have hreal : (0 - (n : ℝ) / Real.sqrt (d : ℝ)) *
        (2 * Real.pi * centeredIndex d b / Real.sqrt (d : ℝ)) =
        2 * Real.pi * (((-n : ℤ) : ℝ) * centeredIndex d b) / (d : ℝ) := by
      push_cast
      field_simp [hs_ne, hd_ne]
      rw [sq, hsq]
      ring
    rw [hreal]; push_cast; ring
  rw [hker, centered_dirichlet_sum hd (-n)]
  have hiff := dvd_neg_iff_eq_zero hd hn_lo hn_hi
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hnd : ¬ ((d : ℤ) ∣ (-n)) := fun h => hn0 (hiff.mp h)
    simp [hn0, hnd]

/-- Confirmed erratum `e001` (Eq. (16) PDF p. 7 & Eq. (3) PDF p. 4 — counterexample in
even dimension): at `d = 2` (a qubit), `n_B = 1`, `a = φ̄_B` (`n = -1`), and `ρ = |+⟩⟨+|`
(all matrix entries `1/2`), the exact value is `N_sys(-1/√2 | [0, 1/√2]) = -1/2`, whereas
the printed Eq. (16) without `(-1)^{d - 1}` predicts `M_sys(0; -1/√2) = +1/2 ≠ -1/2`. -/
public theorem erratum_e001_eq3_eq16_even_dim_sign :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ => (1 / 2 : ℂ)
    centeredMoyal 2 ρ 0 (-1) = (1 / 2 : ℂ) ∧
    centeredNsys 2 ρ 0 ((1 : ℝ) / Real.sqrt 2) (-1) = -(1 / 2 : ℂ) ∧
    centeredNsys 2 ρ 0 ((1 : ℝ) / Real.sqrt 2) (-1) ≠ centeredMoyal 2 ρ 0 (-1) := by
  intro ρ
  have hmoy : centeredMoyal 2 ρ 0 (-1) = (1 / 2 : ℂ) := by
    unfold centeredMoyal ρ
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hnsys : centeredNsys 2 ρ 0 ((1 : ℝ) / Real.sqrt 2) (-1) = -(1 / 2 : ℂ) := by
    have h := centeredNsys_discrete_exact (d := 2) (by norm_num) ρ 0 (nB := 1) (n := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hal : aliasPartner 2 1 = -1 := by unfold aliasPartner; norm_num
    rw [hal] at h
    simp only [Int.reduceNeg, show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, zero_add] at h
    have h1 : (((1 : ℤ) : ℝ) / Real.sqrt (2 : ℕ)) = (1 : ℝ) / Real.sqrt 2 := by norm_num
    rw [h1] at h
    rw [h, hmoy]
    norm_num
  refine ⟨hmoy, hnsys, ?_⟩
  rw [hmoy, hnsys]
  norm_num

/-! ### Section 3: Modular Translation Eq. (19), `d = 2` Pauli Form, and `d > 2` Non-Rotation -/

/-- Exact operator `exp(i z δ_a B̂)` in the `|A⟩` eigenbasis:
`(exp(i z δ_a B̂))_{j', j} = ∑_b U_{j', b} exp(2 π i z m(b) / d) U*_{j, b}`. -/
public def modularShiftOp (d : ℕ) (z : ℤ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j' j =>
    ∑ b : Fin d,
      centeredFourierMatrix d j' b *
        Complex.exp (2 * Real.pi * Complex.I * (((z : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) *
        starRingEnd ℂ (centeredFourierMatrix d j b)

/-- Eq. (19) (with repaired modular decomposition `j - z = r · d + j'`):
`⟨j' | exp(i z δ_a B̂) | j⟩ = (-1)^{|r| · (d - 1)}` if `j' ≡ j - z (mod d)` with quotient
`r = ((j : ℤ) - z - j') / d`, and `0` otherwise. -/
public theorem modularShiftOp_apply {d : ℕ} (hd : 0 < d) (z : ℤ) (j' j : Fin d) :
    modularShiftOp d z j' j =
      if (d : ℤ) ∣ ((j'.1 : ℤ) - (j.1 : ℤ) + z) then
        (-1 : ℂ) ^ ((((j'.1 : ℤ) - (j.1 : ℤ) + z) / (d : ℤ)).natAbs * (d - 1))
      else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = ((d : ℂ)⁻¹) := by
    have h : ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) = ((d : ℝ)⁻¹) := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hd_pos)]
    have hC : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast h
    simpa [Complex.ofReal_inv, Complex.ofReal_natCast] using hC
  unfold modularShiftOp
  simp only [Matrix.of_apply]
  have hsum :
      ∑ b : Fin d,
          centeredFourierMatrix d j' b *
            Complex.exp (2 * Real.pi * Complex.I * (((z : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) *
            starRingEnd ℂ (centeredFourierMatrix d j b) =
      ((d : ℂ)⁻¹) * ∑ b : Fin d,
          Complex.exp (2 * Real.pi * Complex.I *
            (((((j'.1 : ℤ) - (j.1 : ℤ) + z : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold centeredFourierMatrix
    simp only [Matrix.of_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ)
        (2 * ↑Real.pi * Complex.I * ↑(centeredIndex d j * centeredIndex d b) / ↑d) =
        -(2 * ↑Real.pi * Complex.I * ↑(centeredIndex d j * centeredIndex d b) / ↑d) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj]
    calc ((↑√↑d)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(centeredIndex d j' * centeredIndex d b) / ↑d)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ↑((z : ℝ) * centeredIndex d b) / ↑d) *
            ((↑√↑d)⁻¹ * Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑(centeredIndex d j * centeredIndex d b) / ↑d)))
        = ((↑√↑d)⁻¹ * (↑√↑d)⁻¹) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(centeredIndex d j' * centeredIndex d b) / ↑d) *
             Complex.exp (2 * ↑Real.pi * Complex.I * ↑((z : ℝ) * centeredIndex d b) / ↑d) *
             Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑(centeredIndex d j * centeredIndex d b) / ↑d))) := by ring
      _ = ((d : ℂ)⁻¹) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ↑(centeredIndex d j' * centeredIndex d b) / ↑d +
              2 * ↑Real.pi * Complex.I * ↑((z : ℝ) * centeredIndex d b) / ↑d +
              -(2 * ↑Real.pi * Complex.I * ↑(centeredIndex d j * centeredIndex d b) / ↑d)) := by
            rw [hsqrt, ← Complex.exp_add, ← Complex.exp_add]
      _ = ((d : ℂ)⁻¹) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((((j'.1 : ℤ) - (j.1 : ℤ) + z : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) / (d : ℂ)) := by
            congr 2
            have hdiff : centeredIndex d j' - centeredIndex d j + (z : ℝ) =
                (((j'.1 : ℤ) - (j.1 : ℤ) + z : ℤ) : ℝ) := by
              unfold centeredIndex; push_cast; ring
            have hmul : centeredIndex d j' * centeredIndex d b + (z : ℝ) * centeredIndex d b -
                centeredIndex d j * centeredIndex d b =
                (((j'.1 : ℤ) - (j.1 : ℤ) + z : ℤ) : ℝ) * centeredIndex d b := by
              linear_combination centeredIndex d b * hdiff
            have hmulC : ((centeredIndex d j' * centeredIndex d b : ℝ) : ℂ) +
                (((z : ℝ) * centeredIndex d b : ℝ) : ℂ) -
                ((centeredIndex d j * centeredIndex d b : ℝ) : ℂ) =
                (((((j'.1 : ℤ) - (j.1 : ℤ) + z : ℤ) : ℝ) * centeredIndex d b : ℝ) : ℂ) := by
              exact_mod_cast hmul
            rw [← hmulC]; ring
  rw [hsum, centered_dirichlet_sum hd ((j'.1 : ℤ) - (j.1 : ℤ) + z)]

/-- Appendix Eq. (19) full-period parity: `exp(i d δ_a B̂) = (-1)^{d - 1} · 1` (equals `+1`
in odd dimensions and `-1` in even dimensions). -/
public theorem modularShiftOp_period {d : ℕ} (hd : 0 < d) :
    modularShiftOp d (d : ℤ) = ((-1 : ℂ) ^ (d - 1)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext j' j
  rw [modularShiftOp_apply hd]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hiff : (d : ℤ) ∣ ((j'.1 : ℤ) - (j.1 : ℤ) + (d : ℤ)) ↔ j' = j := by
    constructor
    · rintro ⟨m, hm⟩
      have h1 : (j'.1 : ℤ) < (d : ℤ) := by exact_mod_cast j'.2
      have h2 : (j.1 : ℤ) < (d : ℤ) := by exact_mod_cast j.2
      have hm1 : m = 1 := by nlinarith
      rw [hm1, mul_one] at hm
      exact Fin.ext (by omega)
    · rintro rfl; simp
  by_cases hjj : j' = j
  · subst hjj
    simp [Int.ediv_self (by omega : (d : ℤ) ≠ 0)]
  · have hnd : ¬ ((d : ℤ) ∣ ((j'.1 : ℤ) - (j.1 : ℤ) + (d : ℤ))) := fun h => hjj (hiff.mp h)
    simp [hjj, hnd]

/-- Exact `d = 2` complementary operators `Â` and `B̂` in the `{|-1/2⟩, |+1/2⟩}` basis
(where `j = 0` has `m = -1/2` and `j = 1` has `m = +1/2`):
`Â = -(1 / (2 √2)) σ_z` (or `+(1 / (2 √2)) σ_z` in `{|+1/2⟩, |-1/2⟩}`) and
`B̂ = U diag(B_0, B_1) U†` has exact off-diagonal entries `± i π / √2`, i.e., `‖B̂‖ = π / √2`
(`B̂ = ± (π / √2) σ_y`), HALF the magnitude of the printed `-√2 π σ_y` on PDF p. 9. -/
public theorem d2_B_operator_exact :
    let Bmat : Matrix (Fin 2) (Fin 2) ℂ :=
      centeredFourierMatrix 2 * Matrix.diagonal (fun k => ((eigB 2 k : ℝ) : ℂ)) *
        (centeredFourierMatrix 2).conjTranspose
    Bmat 0 0 = 0 ∧ Bmat 1 1 = 0 ∧
    Bmat 0 1 = -Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) ∧
    Bmat 1 0 = Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) := by
  intro Bmat
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hpi4 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [← Complex.exp_add]
    have : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  have hnegpi4 : Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = -Complex.I := by
    rw [← Complex.exp_add]
    have : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) + -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        -((Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have he0 : eigB 2 0 = -(Real.pi / Real.sqrt 2) := by
    unfold eigB centeredIndex spinS; norm_num; ring
  have he1 : eigB 2 1 = Real.pi / Real.sqrt 2 := by
    unfold eigB centeredIndex spinS; norm_num; ring
  have hu00 : centeredFourierMatrix 2 0 0 =
      ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    unfold centeredFourierMatrix centeredIndex spinS
    simp only [Matrix.of_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
    congr 2; push_cast; ring
  have hu11 : centeredFourierMatrix 2 1 1 =
      ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    unfold centeredFourierMatrix centeredIndex spinS
    simp only [Matrix.of_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    congr 2; push_cast; ring
  have hu01 : centeredFourierMatrix 2 0 1 =
      ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
    unfold centeredFourierMatrix centeredIndex spinS
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    congr 2; push_cast; ring
  have hu10 : centeredFourierMatrix 2 1 0 =
      ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
    unfold centeredFourierMatrix centeredIndex spinS
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    congr 2; push_cast; ring
  have hconj_pos : starRingEnd ℂ (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hconj_neg : starRingEnd ℂ (Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) =
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  have hcancel_e : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hsqrtC : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = (1 / 2 : ℝ) := by
      rw [← mul_inv, hs2]; norm_num
    have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast h
    simpa [Complex.ofReal_inv] using hC
  have hentry : ∀ a b : Fin 2,
      Bmat a b = centeredFourierMatrix 2 a 0 * ((eigB 2 0 : ℝ) : ℂ) *
          starRingEnd ℂ (centeredFourierMatrix 2 b 0) +
        centeredFourierMatrix 2 a 1 * ((eigB 2 1 : ℝ) : ℂ) *
          starRingEnd ℂ (centeredFourierMatrix 2 b 1) := by
    intro a b
    dsimp only [Bmat]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.star_def, mul_ite, mul_zero,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hentry 0 0, hu00, hu01, he0, he1, map_mul, map_mul, map_inv₀, Complex.conj_ofReal,
      hconj_pos, hconj_neg]
    push_cast
    linear_combination (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
      ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ))) * (hcancel_e - hcancel_e)
  · rw [hentry 1 1, hu10, hu11, he0, he1, map_mul, map_mul, map_inv₀, Complex.conj_ofReal,
      hconj_pos, hconj_neg]
    push_cast
    linear_combination (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
      ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ))) * (hcancel_e - hcancel_e)
  · rw [hentry 0 1, hu00, hu01, hu10, hu11, he0, he1, map_mul, map_mul, map_inv₀,
      Complex.conj_ofReal, hconj_pos, hconj_neg]
    push_cast
    calc ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) *
            -((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) *
            ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) +
          ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)))) *
            ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) *
            ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4))))
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) *
            (-(Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
                Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) +
              Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4))) *
                Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)))) := by ring
      _ = (1 / 2 : ℂ) * ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) * (-Complex.I + -Complex.I) := by
            rw [hsqrtC, show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
              hpi4, hnegpi4]
      _ = -Complex.I * ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) := by ring
  · rw [hentry 1 0, hu00, hu01, hu10, hu11, he0, he1, map_mul, map_mul, map_inv₀,
      Complex.conj_ofReal, hconj_pos, hconj_neg]
    push_cast
    calc ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)))) *
            -((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) *
            ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)))) +
          ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) *
            ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) *
            ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)))
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) *
            (-(Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4))) *
                Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4)))) +
              Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
                Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) := by ring
      _ = (1 / 2 : ℂ) * ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) * (-(-Complex.I) + Complex.I) := by
            rw [hsqrtC, show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
              hpi4, hnegpi4]
      _ = Complex.I * ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) := by ring

/-- Confirmed erratum `e003` (Appendix, PDF p. 9):
(i) For `d = 2`, the eigenvalues of `B̂` are `± π / √2` (`B̂ = -(π / √2) σ_y`), whereas the
printed formula `-√2 π σ_y` has eigenvalues `± √2 π` (off by a factor of `2`);
(ii) Below Eq. (19), the modular decomposition is printed as `l = r_l + μ(l)` missing the
factor `d`, which is non-unique for `d = 2` (`0 + 1/2 = 1 + (-1/2)`). -/
public theorem erratum_e003_d2_B_and_mod_decomp :
    eigB 2 1 = Real.pi / Real.sqrt 2 ∧
    eigB 2 1 ≠ Real.sqrt 2 * Real.pi ∧
    ((0 : ℝ) + (1 / 2 : ℝ) = (1 : ℝ) + (-(1 / 2 : ℝ))) := by
  have he1 : eigB 2 1 = Real.pi / Real.sqrt 2 := by
    unfold eigB centeredIndex spinS; norm_num; ring
  refine ⟨he1, ?_, by norm_num⟩
  rw [he1]
  intro heq
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmul : Real.pi / Real.sqrt 2 * Real.sqrt 2 = (Real.sqrt 2 * Real.pi) * Real.sqrt 2 := by
    rw [heq]
  have hs_ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hs_ne] at hmul
  have h2 : Real.pi = 2 * Real.pi := by nlinarith [hs2, hmul]
  linarith [Real.pi_pos]

/-- Final Considerations (PDF p. 8): for `d > 2`, no `SO(3)` spin rotation satisfies the
conjugate-basis flip condition `|(2 z + 1) d / 2| = 1`, i.e., `(2 z + 1) d = ± 2` holds
if and only if `d = 2` and `z ∈ {0, -1}`. -/
public theorem rotation_realization_iff_dim_two {d : ℕ} (hd : 0 < d) (z : ℤ) :
    ((2 * z + 1) * (d : ℤ) = 2 ∨ (2 * z + 1) * (d : ℤ) = -2) ↔
      d = 2 ∧ (z = 0 ∨ z = -1) := by
  constructor
  · rintro (h | h)
    · have hodd : (2 * z + 1) ≠ 0 := by omega
      have hpos : 0 < 2 * z + 1 := by nlinarith
      have hle : 2 * z + 1 ≤ 2 := by nlinarith
      have hz0 : z = 0 := by omega
      rw [hz0] at h
      exact ⟨by omega, Or.inl hz0⟩
    · have hneg : 2 * z + 1 < 0 := by nlinarith
      have hge : -2 ≤ 2 * z + 1 := by nlinarith
      have hzm1 : z = -1 := by omega
      rw [hzm1] at h
      exact ⟨by omega, Or.inr hzm1⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · left; norm_num
    · right; norm_num

/-- Multi-qubit `Â` construction (PDF p. 8): for `N` distinguishable qubits, the diagonal
observable `A_raw(k) = ∑_{p=0}^{N-1} 2^p σ_{z,p}(k)` (`σ_{z,p}(k) = 2 bit_p(k) - 1`)
equals `2 k - (2^N - 1)`, so rescaling by `1 / (2 √(2^N))` reproduces the exact centered
spectrum `eigA (2^N)` for every computational basis state `k : Fin (2^N)`. -/
public theorem multiQubit_A_spectrum (N : ℕ) (k : Fin (2 ^ N)) :
    (∑ p : Fin N, ((2 ^ p.1 : ℕ) : ℝ) * (if k.1.testBit p.1 then (1 : ℝ) else -1)) /
        (2 * Real.sqrt ((2 ^ N : ℕ) : ℝ)) =
      eigA (2 ^ N) k := by
  have hsum_nat : ∀ (n m : ℕ), m < 2 ^ n →
      ∑ p ∈ Finset.range n, ((2 ^ p : ℕ) : ℝ) * (if m.testBit p then (1 : ℝ) else -1) =
        2 * (m : ℝ) - ((2 ^ n : ℕ) : ℝ) + 1 := by
    intro n
    induction n with
    | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        simp
    | succ n ih =>
        intro m hm
        rw [Finset.sum_range_succ']
        have hhalf : m / 2 < 2 ^ n := by
          rw [pow_succ'] at hm; omega
        have hstep : ∑ p ∈ Finset.range n,
            ((2 ^ (p + 1) : ℕ) : ℝ) * (if m.testBit (p + 1) then (1 : ℝ) else -1) =
            2 * ∑ p ∈ Finset.range n,
              ((2 ^ p : ℕ) : ℝ) * (if (m / 2).testBit p then (1 : ℝ) else -1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [pow_succ', Nat.testBit_succ]
          push_cast; ring
        rw [hstep, ih (m / 2) hhalf]
        have hbit0 : m.testBit 0 = decide (m % 2 = 1) := by
          rw [Nat.testBit_zero]
        rw [hbit0]
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
        have hdiv : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
        have hdivR : 2 * ((m / 2 : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast hdiv
        rcases hmod with h0 | h1
        · rw [h0] at hdivR; simp [h0, pow_succ'] at hdivR ⊢; linarith
        · rw [h1] at hdivR; simp [h1, pow_succ'] at hdivR ⊢; linarith
  have hfin : ∑ p : Fin N, ((2 ^ p.1 : ℕ) : ℝ) * (if k.1.testBit p.1 then (1 : ℝ) else -1) =
      2 * (k.1 : ℝ) - ((2 ^ N : ℕ) : ℝ) + 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun p => ((2 ^ p : ℕ) : ℝ) * (if k.1.testBit p then (1 : ℝ) else -1))]
    exact hsum_nat N k.1 k.2
  rw [hfin]
  unfold eigA centeredIndex spinS
  have hs_ne : Real.sqrt ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hs_ne]
  ring

/-! ### Section 4: Continuous-Probe Bochner Integral Derivation (Eqs. (2), (9)–(12), Repaired Eq. (3)) -/

/-- Dot product `φ · J = φ_A J_A + φ_B J_B` on the two-probe plane `ℝ × ℝ`. -/
public def probeDot (φ J : ℝ × ℝ) : ℝ := φ.1 * J.1 + φ.2 * J.2

/-- Eq. (2): Continuous probe Moyal quasicharacteristic function
`M_pr(φ; j) = ∫ dJ exp(i φ · J) K_pr(J + j/2, J - j/2)`. -/
public def probeMoyal (Kpr : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (φ j : ℝ × ℝ) : ℂ :=
  ∫ J : ℝ × ℝ,
    Complex.exp (Complex.I * ((probeDot φ J : ℝ) : ℂ)) *
      Kpr (J.1 + j.1 / 2, J.2 + j.2 / 2) (J.1 - j.1 / 2, J.2 - j.2 / 2)

private instance :
    MeasureTheory.Measure.IsAddRightInvariant (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
  show MeasureTheory.Measure.IsAddRightInvariant
    (MeasureTheory.volume.prod MeasureTheory.volume) from inferInstance

private theorem measurePreserving_shear_sub :
    MeasureTheory.MeasurePreserving
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1 - p.2, p.2))
      MeasureTheory.volume MeasureTheory.volume := by
  have hmeas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1 - p.2, p.2)) :=
    (measurable_fst.sub measurable_snd).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [MeasureTheory.Measure.map_apply hmeas hs]
  have hpre : MeasurableSet ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1 - p.2, p.2)) ⁻¹' s) :=
    hmeas hs
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ))) =
      MeasureTheory.volume.prod MeasureTheory.volume := rfl
  rw [hvol, MeasureTheory.Measure.prod_apply_symm hpre, MeasureTheory.Measure.prod_apply_symm hs]
  refine MeasureTheory.lintegral_congr fun J => ?_
  have hset : (fun μ : ℝ × ℝ => (μ, J)) ⁻¹' ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1 - p.2, p.2)) ⁻¹' s) =
      (fun μ : ℝ × ℝ => μ - J) ⁻¹' ((fun μ : ℝ × ℝ => (μ, J)) ⁻¹' s) := rfl
  rw [hset]
  exact (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume J).measure_preimage
    (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

/-- Eq. (9): Convolution factorization `Z(φ) = z₀(φ) · Z_int(φ)` of the joint readout
characteristic function when `P(μ) = ∫ dJ p₀(μ - J) P_int(J)`. -/
public theorem characteristic_convolution_factorization
    (p0 Pint : (ℝ × ℝ) → ℂ) (φ : ℝ × ℝ)
    (hp0 : MeasureTheory.Integrable p0) (hPint : MeasureTheory.Integrable Pint) :
    (∫ μ : ℝ × ℝ, Complex.exp (Complex.I * ((probeDot φ μ : ℝ) : ℂ)) *
        ∫ J : ℝ × ℝ, p0 (μ - J) * Pint J) =
      (∫ u : ℝ × ℝ, Complex.exp (Complex.I * ((probeDot φ u : ℝ) : ℂ)) * p0 u) *
      (∫ J : ℝ × ℝ, Complex.exp (Complex.I * ((probeDot φ J : ℝ) : ℂ)) * Pint J) := by
  let e : (ℝ × ℝ) → ℂ := fun x => Complex.exp (Complex.I * ((probeDot φ x : ℝ) : ℂ))
  have he_cont : Continuous e := by
    dsimp only [e, probeDot]; fun_prop
  have he_norm : ∀ x, ‖e x‖ = 1 := by
    intro x; dsimp only [e]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun p => e p.1 * (p0 (p.1 - p.2) * Pint p.2)
  have hg_int : MeasureTheory.Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p0 (p.1 - p.2) * Pint p.2) :=
    measurePreserving_shear_sub.integrable_comp_of_integrable (hp0.mul_prod hPint)
  have hf_int : MeasureTheory.Integrable f := by
    refine hg_int.bdd_mul (c := 1) (he_cont.comp continuous_fst).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => le_of_eq (he_norm p.1)
  have hstep1 :
      (∫ μ : ℝ × ℝ, e μ * ∫ J : ℝ × ℝ, p0 (μ - J) * Pint J) =
        ∫ μ : ℝ × ℝ, ∫ J : ℝ × ℝ, f (μ, J) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
  rw [hstep1, MeasureTheory.integral_integral_swap hf_int]
  have hinner : ∀ J : ℝ × ℝ,
      (∫ μ : ℝ × ℝ, f (μ, J)) =
        (∫ u : ℝ × ℝ, e u * p0 u) * (e J * Pint J) := by
    intro J
    have hshift := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
      (fun μ : ℝ × ℝ => e (μ + J) * (p0 μ * Pint J)) J
    have hrew : (fun μ : ℝ × ℝ => e (μ - J + J) * (p0 (μ - J) * Pint J)) =
        (fun μ : ℝ × ℝ => f (μ, J)) := by
      ext μ; simp [f, sub_add_cancel]
    rw [hrew] at hshift
    rw [hshift]
    have hsplit : (fun u : ℝ × ℝ => e (u + J) * (p0 u * Pint J)) =
        (fun u : ℝ × ℝ => (e u * p0 u) * (e J * Pint J)) := by
      ext u
      dsimp only [e, probeDot]
      have hdot : φ.1 * (u + J).1 + φ.2 * (u + J).2 =
          (φ.1 * u.1 + φ.2 * u.2) + (φ.1 * J.1 + φ.2 * J.2) := by
        simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [hdot]; push_cast; rw [mul_add, Complex.exp_add]; ring
    rw [hsplit, MeasureTheory.integral_mul_const]
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  rfl

/-- Eq. (10) → Eq. (11): Shifting `J ↦ J + (A, B)` transforms the continuous-probe integral
`∫ dJ exp(i φ · J) K_pr(J - (A', B), J - (A'', B))` into
`exp(i φ_A A) · exp(i φ_B B) · M_pr(φ; (-a, 0))`, where `A = (A' + A'')/2` and `a = A' - A''`. -/
public theorem probe_integral_shift_eq_moyal
    (Kpr : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (φ : ℝ × ℝ) (A' A'' B : ℝ) :
    (∫ J : ℝ × ℝ,
        Complex.exp (Complex.I * ((probeDot φ J : ℝ) : ℂ)) *
          Kpr (J.1 - A', J.2 - B) (J.1 - A'', J.2 - B)) =
      Complex.exp (Complex.I * ((φ.1 * ((A' + A'') / 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((φ.2 * B : ℝ) : ℂ)) *
        probeMoyal Kpr φ (-(A' - A''), 0) := by
  let A : ℝ := (A' + A'') / 2
  let a : ℝ := A' - A''
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
    (fun J : ℝ × ℝ =>
      Complex.exp (Complex.I * ((probeDot φ J : ℝ) : ℂ)) *
        Kpr (J.1 - A', J.2 - B) (J.1 - A'', J.2 - B)) (A, B)
  rw [← hshift]
  unfold probeMoyal
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun J => ?_)
  have hdot : probeDot φ (J + (A, B)) = φ.1 * A + φ.2 * B + probeDot φ J := by
    unfold probeDot; simp only [Prod.fst_add, Prod.snd_add]; ring
  have h1 : (J + (A, B)).1 - A' = J.1 + (-a) / 2 := by
    simp only [Prod.fst_add, A, a]; ring
  have h2 : (J + (A, B)).2 - B = J.2 := by
    simp only [Prod.snd_add]; ring
  have h3 : (J + (A, B)).1 - A'' = J.1 - (-a) / 2 := by
    simp only [Prod.fst_add, A, a]; ring
  dsimp only
  rw [hdot, h1, h2, h3]
  simp only [zero_div, add_zero, sub_zero]
  dsimp only [A, a]
  push_cast
  rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  ring

/-- Interaction characteristic function `Z_int(φ)` of Eq. (10) (PDF p. 6), obtained by summing
over `B, A', A''` with the centered Fourier-conjugate matrix `⟨B | A'⟩ = U*_{A', B}`. -/
public def interactionCharFn (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (Kpr : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (φ : ℝ × ℝ) : ℂ :=
  ∑ b : Fin d, ∑ p : Fin d × Fin d,
    (∫ J : ℝ × ℝ,
      Complex.exp (Complex.I * ((probeDot φ J : ℝ) : ℂ)) *
        Kpr (J.1 - eigA d p.1, J.2 - eigB d b) (J.1 - eigA d p.2, J.2 - eigB d b)) *
      starRingEnd ℂ (centeredFourierMatrix d p.1 b) * ρ p.1 p.2 *
      centeredFourierMatrix d p.2 b

/-- Repaired Eq. (12) (PDF p. 6): `Z_int(φ)` equals `∑_{n = 1 - d}^{d - 1} M_pr(φ; (-n/√d, 0)) N_sys(n/√d | φ)`
WITHOUT duplicating the smearing factor `z₀(φ)` (which enters only in Eq. (9) `Z(φ) = z₀(φ) Z_int(φ)`). -/
public theorem interactionCharFn_eq_repaired_eq12 {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (Kpr : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (φ : ℝ × ℝ) :
    interactionCharFn d ρ Kpr φ =
      ∑ n ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1),
        probeMoyal Kpr φ (-((n : ℝ) / Real.sqrt (d : ℝ)), 0) *
          centeredNsys d ρ φ.1 φ.2 n := by
  unfold interactionCharFn
  simp_rw [probe_integral_shift_eq_moyal]
  rw [Finset.sum_comm]
  have hpart : ∀ p : Fin d × Fin d,
      (p.1.1 : ℤ) - (p.2.1 : ℤ) ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1) := by
    intro p
    rw [Finset.mem_Icc]
    have h1 : (p.1.1 : ℤ) < (d : ℤ) := by exact_mod_cast p.1.2
    have h2 : (p.2.1 : ℤ) < (d : ℤ) := by exact_mod_cast p.2.2
    constructor <;> omega
  have ha_diff : ∀ p : Fin d × Fin d,
      eigA d p.1 - eigA d p.2 = (((p.1.1 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℝ) / Real.sqrt (d : ℝ) := by
    intro p
    unfold eigA centeredIndex
    push_cast
    have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
    field_simp [hs_ne]
    ring
  -- Group pairs p : Fin d × Fin d by n = p.1 - p.2 ∈ [1 - d, d - 1]
  have hgroup :
      (∑ p : Fin d × Fin d, ∑ b : Fin d,
        Complex.exp (Complex.I * ((φ.1 * ((eigA d p.1 + eigA d p.2) / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((φ.2 * eigB d b : ℝ) : ℂ)) *
          probeMoyal Kpr φ (-(eigA d p.1 - eigA d p.2), 0) *
          starRingEnd ℂ (centeredFourierMatrix d p.1 b) * ρ p.1 p.2 *
          centeredFourierMatrix d p.2 b) =
      ∑ n ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1),
        probeMoyal Kpr φ (-((n : ℝ) / Real.sqrt (d : ℝ)), 0) *
          centeredNsys d ρ φ.1 φ.2 n := by
    have hrhs : ∀ n : ℤ,
        probeMoyal Kpr φ (-((n : ℝ) / Real.sqrt (d : ℝ)), 0) * centeredNsys d ρ φ.1 φ.2 n =
        ∑ p : Fin d × Fin d,
          if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then
            ∑ b : Fin d,
              Complex.exp (Complex.I * ((φ.1 * ((eigA d p.1 + eigA d p.2) / 2) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((φ.2 * eigB d b : ℝ) : ℂ)) *
                probeMoyal Kpr φ (-(eigA d p.1 - eigA d p.2), 0) *
                starRingEnd ℂ (centeredFourierMatrix d p.1 b) * ρ p.1 p.2 *
                centeredFourierMatrix d p.2 b
          else 0 := by
      intro n
      unfold centeredNsys
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hdiff
      · rw [ha_diff p, hdiff]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      · simp
    simp_rw [hrhs]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq (Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1)) ((p.1.1 : ℤ) - (p.2.1 : ℤ))]
    simp [hpart p]
  exact hgroup

/-- Confirmed erratum `e002` (Eq. (12), PDF p. 6 — duplicated smearing factor `z₀(φ)`):
when `Z(φ) = z₀(φ) Z_int(φ)` (Eq. (9)) and `Z_int(φ) = S` (Eq. (11)), the printed Eq. (12)
`Z_int(φ) = z₀(φ) S` contradicts Eq. (11) whenever `z₀(φ) ≠ 1` and `S ≠ 0`. -/
public theorem erratum_e002_eq12_duplicate_z0 {z0 S : ℂ} (hz : z0 ≠ 1) (hS : S ≠ 0) :
    z0 * S ≠ S := by
  intro h
  have h1 : (z0 - 1) * S = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact hz (sub_eq_zero.mp h0)
  · exact hS h0

/-- **Central Theorem (Repaired Eq. (3), PDF p. 4)**: For ALL dimensions `d ≥ 1`, any `φ_A : ℝ`,
and any discrete `φ_B = n_B / √d` with `n_B ∈ [1 - d, d - 1] \ {0}`, the exact interaction
characteristic function satisfies
`Z_int(φ_A, n_B/√d) = M_pr(φ; (-φ_B, 0)) M_sys(φ_A; φ_B) + (-1)^{d-1} M_pr(φ; (-φ̄_B, 0)) M_sys(φ_A; φ̄_B)`
(matching printed Eq. (3) for odd `d` and supplying the exact `(-1)^{d - 1}` sign for even `d`). -/
public theorem central_repaired_eq3 {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (Kpr : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (φA : ℝ) {nB : ℤ} (hnB_ne : nB ≠ 0)
    (hnB_lo : 1 - (d : ℤ) ≤ nB) (hnB_hi : nB ≤ (d : ℤ) - 1) :
    let φB : ℝ := (nB : ℝ) / Real.sqrt (d : ℝ)
    let φB_bar : ℝ := (aliasPartner d nB : ℝ) / Real.sqrt (d : ℝ)
    interactionCharFn d ρ Kpr (φA, φB) =
      probeMoyal Kpr (φA, φB) (-φB, 0) * centeredMoyal d ρ φA nB +
      (-1 : ℂ) ^ (d - 1) * probeMoyal Kpr (φA, φB) (-φB_bar, 0) *
        centeredMoyal d ρ φA (aliasPartner d nB) := by
  intro φB φB_bar
  rw [interactionCharFn_eq_repaired_eq12 hd]
  have hnB_mem : nB ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1) := Finset.mem_Icc.mpr ⟨hnB_lo, hnB_hi⟩
  have hbar_mem : aliasPartner d nB ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1) := by
    rw [Finset.mem_Icc]; unfold aliasPartner; split_ifs <;> omega
  have hsum :
      ∑ n ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1),
        probeMoyal Kpr (φA, φB) (-((n : ℝ) / Real.sqrt (d : ℝ)), 0) *
          centeredNsys d ρ φA φB n =
      ∑ n ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1),
        ((if n = nB then
            probeMoyal Kpr (φA, φB) (-φB, 0) * centeredMoyal d ρ φA nB else 0) +
         (if n = aliasPartner d nB then
            (-1 : ℂ) ^ (d - 1) * probeMoyal Kpr (φA, φB) (-φB_bar, 0) *
              centeredMoyal d ρ φA (aliasPartner d nB) else 0)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_bounds := Finset.mem_Icc.mp hn
    rw [centeredNsys_discrete_exact hd ρ φA hnB_ne hnB_lo hnB_hi hn_bounds.1 hn_bounds.2]
    rw [mul_add]
    congr 1
    · split_ifs with h1
      · subst h1; rfl
      · simp
    · split_ifs with h2
      · subst h2; dsimp only [φB_bar]; ring
      · simp
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [hnB_mem, hbar_mem]

/-- Exact `φ_B = 0` single-term identity from Eq. (17):
`Z_int(φ_A, 0) = M_pr((φ_A, 0); (0, 0)) · M_sys(φ_A; 0)`. -/
public theorem central_eq3_zero {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (Kpr : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (φA : ℝ) :
    interactionCharFn d ρ Kpr (φA, 0) =
      probeMoyal Kpr (φA, 0) (0, 0) * centeredMoyal d ρ φA 0 := by
  rw [interactionCharFn_eq_repaired_eq12 hd]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1) := by
    rw [Finset.mem_Icc]; omega
  have hsum :
      ∑ n ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1),
        probeMoyal Kpr (φA, 0) (-((n : ℝ) / Real.sqrt (d : ℝ)), 0) *
          centeredNsys d ρ φA 0 n =
      ∑ n ∈ Finset.Icc (1 - (d : ℤ)) ((d : ℤ) - 1),
        if n = 0 then probeMoyal Kpr (φA, 0) (0, 0) * centeredMoyal d ρ φA 0 else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_bounds := Finset.mem_Icc.mp hn
    rw [centeredNsys_zero_exact hd ρ φA hn_bounds.1 hn_bounds.2]
    split_ifs with h0
    · subst h0; simp
    · simp
  rw [hsum, Finset.sum_ite_eq']
  simp [h0_mem]

/-! ### Section 5: Asymptotic `d → ∞` Vanishing of the Aliased Term & Resource Comparison -/

/-- Uniform bound on the discrete Moyal quasicharacteristic function:
for EVERY `d ≥ 1` and EVERY positive semidefinite unit-trace density matrix `ρ`
(satisfying `‖ρ j k‖ ≤ √((ρ j j).re * (ρ k k).re)`, `0 ≤ (ρ j j).re`, and `∑ j, (ρ j j).re = 1`),
`‖centeredMoyal d ρ φ_A n‖ ≤ 1` uniformly in `d, φ_A, n`. -/
public theorem centeredMoyal_norm_le_one {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hdiag_nonneg : ∀ j : Fin d, 0 ≤ (ρ j j).re)
    (htrace : ∑ j : Fin d, (ρ j j).re = 1)
    (hcs : ∀ j k : Fin d, ‖ρ j k‖ ≤ Real.sqrt ((ρ j j).re * (ρ k k).re))
    (φA : ℝ) (n : ℤ) :
    ‖centeredMoyal d ρ φA n‖ ≤ 1 := by
  unfold centeredMoyal
  have htri :
      ‖∑ p : Fin d × Fin d,
          if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then
            Complex.exp (Complex.I * ((φA * ((eigA d p.1 + eigA d p.2) / 2) : ℝ) : ℂ)) * ρ p.1 p.2
          else 0‖ ≤
        ∑ p : Fin d × Fin d,
          if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then
            Real.sqrt ((ρ p.1 p.1).re * (ρ p.2 p.2).re)
          else 0 := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p _ => ?_)
    split_ifs
    · rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hcs p.1 p.2
    · simp
  -- By AM-GM: √(ρ_{j,j} ρ_{k,k}) ≤ (ρ_{j,j} + ρ_{k,k}) / 2, and each j appears at most once as p.1
  -- and each k appears at most once as p.2 on the diagonal slice p.1 - p.2 = n!
  have hamgm :
      ∑ p : Fin d × Fin d,
          (if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then
            Real.sqrt ((ρ p.1 p.1).re * (ρ p.2 p.2).re) else 0) ≤
        (1 / 2 : ℝ) *
          ((∑ p : Fin d × Fin d, if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then (ρ p.1 p.1).re else 0) +
           (∑ p : Fin d × Fin d, if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then (ρ p.2 p.2).re else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · have ha := hdiag_nonneg p.1
      have hb := hdiag_nonneg p.2
      have hsq : Real.sqrt ((ρ p.1 p.1).re * (ρ p.2 p.2).re) =
          Real.sqrt (ρ p.1 p.1).re * Real.sqrt (ρ p.2 p.2).re := Real.sqrt_mul ha _
      rw [hsq]
      nlinarith [sq_nonneg (Real.sqrt (ρ p.1 p.1).re - Real.sqrt (ρ p.2 p.2).re),
        Real.sq_sqrt ha, Real.sq_sqrt hb]
    · simp
  have hsum1 :
      (∑ p : Fin d × Fin d, if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then (ρ p.1 p.1).re else 0) ≤ 1 := by
    rw [Fintype.sum_prod_type, ← htrace]
    refine Finset.sum_le_sum fun j _ => ?_
    -- For fixed j, at most one k : Fin d satisfies j - k = n
    by_cases hex : ∃ k : Fin d, (j.1 : ℤ) - (k.1 : ℤ) = n
    · rcases hex with ⟨k0, hk0⟩
      have huniq : ∀ k : Fin d, ((j.1 : ℤ) - (k.1 : ℤ) = n) ↔ k = k0 := by
        intro k
        constructor
        · intro h; exact Fin.ext (by omega)
        · rintro rfl; exact hk0
      simp_rw [huniq]
      simp
    · push Not at hex
      have h0 : ∀ k : Fin d, (if (j.1 : ℤ) - (k.1 : ℤ) = n then (ρ j j).re else 0) = 0 := by
        intro k; simp [hex k]
      simp_rw [h0, Finset.sum_const_zero]
      exact hdiag_nonneg j
  have hsum2 :
      (∑ p : Fin d × Fin d, if (p.1.1 : ℤ) - (p.2.1 : ℤ) = n then (ρ p.2 p.2).re else 0) ≤ 1 := by
    rw [Fintype.sum_prod_type_right, ← htrace]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hex : ∃ j : Fin d, (j.1 : ℤ) - (k.1 : ℤ) = n
    · rcases hex with ⟨j0, hj0⟩
      have huniq : ∀ j : Fin d, ((j.1 : ℤ) - (k.1 : ℤ) = n) ↔ j = j0 := by
        intro j
        constructor
        · intro h; exact Fin.ext (by omega)
        · rintro rfl; exact hj0
      simp_rw [huniq]
      simp
    · push Not at hex
      have h0 : ∀ j : Fin d, (if (j.1 : ℤ) - (k.1 : ℤ) = n then (ρ k k).re else 0) = 0 := by
        intro j; simp [hex j]
      simp_rw [h0, Finset.sum_const_zero]
      exact hdiag_nonneg k
  linarith [htri, hamgm, hsum1, hsum2]

/-- Asymptotic `d → ∞` divergence of the aliased frequency `φ̄_B(d)` (PDF p. 4):
for any fixed nonzero `φ_B ≠ 0`, setting `n_B(d) = ⌊φ_B √d⌋`, the aliased shift
`|φ̄_B(d)| = |(n_B(d) - sgn(n_B(d)) d) / √d|` diverges to `+∞` as `d → ∞`
(in fact `√d - |φ_B| - 1 ≤ |φ̄_B(d)|` for all sufficiently large `d`). -/
public theorem alias_shift_tendsto_atTop {φB : ℝ} (hφB : φB ≠ 0) :
    Filter.Tendsto
      (fun d : ℕ => |(aliasPartner d ⌊φB * Real.sqrt (d : ℝ)⌋ : ℝ) / Real.sqrt (d : ℝ)|)
      Filter.atTop Filter.atTop := by
  have hsqrt_top : Filter.Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlow_top : Filter.Tendsto (fun d : ℕ => Real.sqrt (d : ℝ) - |φB| - 1)
      Filter.atTop Filter.atTop :=
    (hsqrt_top.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlow_top
  have hev : ∀ᶠ d : ℕ in Filter.atTop, (|φB| + 2) / |φB| + 1 ≤ Real.sqrt (d : ℝ) :=
    hsqrt_top.eventually_ge_atTop _
  filter_upwards [hev] with d hd
  have hφB_pos : 0 < |φB| := abs_pos.mpr hφB
  have hsd_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by
    have : 0 ≤ (|φB| + 2) / |φB| := by positivity
    linarith
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := by linarith
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
  set n : ℤ := ⌊φB * Real.sqrt (d : ℝ)⌋
  have hfl_le : (n : ℝ) ≤ φB * Real.sqrt (d : ℝ) := Int.floor_le _
  have hfl_gt : φB * Real.sqrt (d : ℝ) - 1 < (n : ℝ) := Int.sub_one_lt_floor _
  have hprod_gt : 1 < |φB| * Real.sqrt (d : ℝ) := by
    have h1 : (|φB| + 2) / |φB| < Real.sqrt (d : ℝ) := by linarith
    have h2 : |φB| + 2 < |φB| * Real.sqrt (d : ℝ) := by
      have := (div_lt_iff₀ hφB_pos).mp h1
      linarith
    linarith
  have hdiv : ((d : ℝ) / Real.sqrt (d : ℝ)) = Real.sqrt (d : ℝ) := by
    rw [div_eq_iff (ne_of_gt hsd_pos), hsq]
  unfold aliasPartner
  split_ifs with hn_pos
  · -- n > 0 implies φB > 0
    have hφB_gt0 : 0 < φB := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith [hfl_le, hsd_pos]
    have habs_eq : |φB| = φB := abs_of_pos hφB_gt0
    have hle : (n : ℝ) / Real.sqrt (d : ℝ) ≤ φB := (div_le_iff₀ hsd_pos).mpr hfl_le
    have hval : ((n - (d : ℤ) : ℤ) : ℝ) / Real.sqrt (d : ℝ) =
        (n : ℝ) / Real.sqrt (d : ℝ) - Real.sqrt (d : ℝ) := by
      push_cast; rw [sub_div, hdiv]
    rw [hval]
    have hneg : (n : ℝ) / Real.sqrt (d : ℝ) - Real.sqrt (d : ℝ) ≤ -(Real.sqrt (d : ℝ) - |φB| - 1) := by
      rw [habs_eq]; linarith
    have : Real.sqrt (d : ℝ) - |φB| - 1 ≤ -((n : ℝ) / Real.sqrt (d : ℝ) - Real.sqrt (d : ℝ)) := by
      linarith
    exact le_trans this (neg_le_abs _)
  · -- n ≤ 0 implies φB < 0
    have hφB_lt0 : φB < 0 := by
      by_contra hge
      push Not at hge
      have habs_eq : |φB| = φB := abs_of_nonneg hge
      rw [habs_eq] at hprod_gt
      have : (0 : ℝ) < (n : ℝ) := by linarith [hfl_gt]
      have : (0 : ℤ) < n := by exact_mod_cast this
      exact hn_pos this
    have habs_eq : |φB| = -φB := abs_of_neg hφB_lt0
    have hge : φB - 1 / Real.sqrt (d : ℝ) ≤ (n : ℝ) / Real.sqrt (d : ℝ) := by
      rw [le_div_iff₀ hsd_pos]
      have : (φB - 1 / Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) = φB * Real.sqrt (d : ℝ) - 1 := by
        field_simp [ne_of_gt hsd_pos]
      linarith [hfl_gt, this]
    have hval : ((n + (d : ℤ) : ℤ) : ℝ) / Real.sqrt (d : ℝ) =
        (n : ℝ) / Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ) := by
      push_cast; rw [add_div, hdiv]
    rw [hval]
    have h1div : 1 / Real.sqrt (d : ℝ) ≤ 1 := by
      rw [div_le_one hsd_pos]; exact hsd_ge1
    have hpos : Real.sqrt (d : ℝ) - |φB| - 1 ≤ (n : ℝ) / Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ) := by
      rw [habs_eq]; linarith
    exact le_trans hpos (le_abs_self _)

/-- Asymptotic `d → ∞` vanishing of the aliased term in Eq. (3) (PDF p. 4):
for any fixed `φ_B ≠ 0`, any sequence of physical density matrices `ρ_d` (bounded Moyal
norm `≤ 1`), and any Gaussian-decaying probe Moyal envelope `‖M_pr(φ; (-s, 0))‖ ≤ C exp(-c s²)`
(`c > 0`), the aliased contribution in Repaired Eq. (3) vanishes as `d → ∞`, recovering
the continuous phase-space sequential tomography identity of Di Lorenzo (PRL 2013). -/
public theorem aliased_term_tendsto_zero_gaussian {φB C c : ℝ} (hφB : φB ≠ 0)
    (hc : 0 < c)
    (Mpr_alias Msys_alias : ℕ → ℂ)
    (hMpr : ∀ d, ‖Mpr_alias d‖ ≤
      C * Real.exp (-c * ((aliasPartner d ⌊φB * Real.sqrt (d : ℝ)⌋ : ℝ) / Real.sqrt (d : ℝ)) ^ 2))
    (hMsys : ∀ d, ‖Msys_alias d‖ ≤ 1) :
    Filter.Tendsto
      (fun d : ℕ => (-1 : ℂ) ^ (d - 1) * Mpr_alias d * Msys_alias d)
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_top : Filter.Tendsto
      (fun d : ℕ => ((aliasPartner d ⌊φB * Real.sqrt (d : ℝ)⌋ : ℝ) / Real.sqrt (d : ℝ)) ^ 2)
      Filter.atTop Filter.atTop := by
    have h := alias_shift_tendsto_atTop hφB
    have hpow : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      dsimp only [id]
      nlinarith
    exact (hpow.comp h).congr (fun d => sq_abs _)
  have hneg_bot : Filter.Tendsto
      (fun d : ℕ => -c * ((aliasPartner d ⌊φB * Real.sqrt (d : ℝ)⌋ : ℝ) / Real.sqrt (d : ℝ)) ^ 2)
      Filter.atTop Filter.atBot := by
    have hmul := Filter.Tendsto.const_mul_atTop hc hsq_top
    exact (Filter.tendsto_neg_atTop_atBot.comp hmul).congr (fun d => by simp [neg_mul])
  have hexp_zero : Filter.Tendsto
      (fun d : ℕ => C * Real.exp
        (-c * ((aliasPartner d ⌊φB * Real.sqrt (d : ℝ)⌋ : ℝ) / Real.sqrt (d : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_exp_atBot.comp hneg_bot).const_mul C
    simpa using h
  refine squeeze_zero (fun d => norm_nonneg _) (fun d => ?_) hexp_zero
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖Mpr_alias d‖ * ‖Msys_alias d‖ ≤ ‖Mpr_alias d‖ * 1 :=
        mul_le_mul_of_nonneg_left (hMsys d) (norm_nonneg _)
    _ = ‖Mpr_alias d‖ := mul_one _
    _ ≤ C * Real.exp (-c * ((aliasPartner d ⌊φB * Real.sqrt (d : ℝ)⌋ : ℝ) / Real.sqrt (d : ℝ)) ^ 2) :=
        hMpr d

/-- Resource comparison (PDF pp. 2–3): Di Lorenzo's sequential Fourier-conjugate protocol
uses a single fixed experimental setup (`1`) for every finite Hilbert-space dimension `d ≥ 2`,
strictly fewer than the `d + 1` mutually unbiased basis setups and the `d² - 1` standard
quorum observables. -/
public theorem single_setup_resource_advantage {d : ℕ} (hd : 2 ≤ d) :
    1 < d + 1 ∧ 1 < d ^ 2 - 1 ∧ d + 1 ≤ d ^ 2 - 1 := by
  have hd_le : d + 2 ≤ d ^ 2 := by nlinarith
  omega

end

end

end QatlibQuantumMeasurement.Papers.SeqFourier13