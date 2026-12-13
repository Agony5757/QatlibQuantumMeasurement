module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.HighEffQST10.QNDTomography

/-!
# High-Efficiency QND Quantum State Tomography: Steady-State Spectra, Two-Qubit Protocol & Errata Audit

Complete operator-, circuit-, and steady-state companion to `QNDTomography.lean` for
J. S. Huang, L. F. Wei, and C. H. Oh,
*High efficiency tomographic reconstruction of quantum states by quantum nondemolition measurements*,
arXiv:1009.4252v1:

1. **Driven Cavity & Dispersive QND Steady-State Spectra (`Eqs. 8–9`, `12–13`, `23–24`, pp. 2–6)**:
   - Empty-cavity steady-state solution `Eqs. (8a–8b) → Eq. (9)`;
   - Single-qubit dispersive master-equation moment system `Eqs. (12a–12d) → Eq. (13)`, exact
     `γ_{1,1} = 0` two-Lorentzian double-peak spectrum at shifts `±Γ_1` weighted by `|β_0|², |β_1|²`,
     and exact decay ODE solution `⟨σ_z1(t)⟩ = e^{-γ_{1,1} t}(⟨σ_z1(0)⟩ + 1) - 1` (p. 3);
   - Two-qubit 4×4 steady-state moment system `Eqs. (23a–23e) → Eq. (24)` and exact
     `γ_{1,1} = γ_{1,2} = 0` four-Lorentzian spectrum at shifts `±Γ_1 ± Γ_2` weighted by
     `|α_1|², |α_2|², |α_3|², |α_4|²`.
2. **Single-Qubit & Two-Qubit Unitary Circuit Synthesis (`Eqs. 16–17`, `p. 4`, `Eq. 29`, `Eqs. 30–31`)**:
   - Exact Pauli-exponential gates `U_x = exp(iπσ_x/4)`, `U_y = exp(iπσ_y/4)`, `U_z = exp(iπσ_z/4)`,
     and exact gate identity `U_y = exp(iπσ_z/4) exp(i3πσ_x/4) exp(i3πσ_z/4)` (p. 4);
   - Matrix conjugation proofs of `Eq. (16)` (`U_x1 ρ_1 U_x1†`) and `Eq. (17)` (`U_y1 ρ_1 U_y1†`);
   - Exact two-qubit FLICFORQ entangling gate `U_FF = exp(iπ(σ_y⊗σ_y + σ_z⊗σ_z)/4)` (`Eq. 29`),
     two-qubit Pauli expansion `Eq. (26)`, Walsh–Hadamard inversion `Eq. (27)`, and exact
     `W = U_FF U_x1` conjugation `Eqs. (30)–(31)`.
3. **Table I Audit (`Erratum e001`), Corrected 6-Setting Protocol & Optimal 5-Setting MUB Protocol**:
   - Proves the exact Heisenberg action of all 6 operations printed in Table I (p. 8): rows 5–6
     (`U_y1 U_z1 U_FF` and `U_y2 U_z2 U_FF`) duplicate the observables of rows 3 and 2 rather than
     measuring `{r_0x, r_y0}` and `{r_x0, r_0y}`, leaving all 4 local Bloch parameters
     `{r_0x, r_0y, r_x0, r_y0}` completely unmeasured (proved with an explicit two-state
     indistinguishability counterexample);
   - Proves the minimal 1-gate fix: dropping `U_z1` and `U_z2` (`U_y1 U_FF`, `U_y2 U_FF`) matches
     Table I's right-hand column element-for-element and achieves full 15-parameter reconstruction;
   - Proves an **optimal 5-setting MUB protocol** `{I, U_x1 U_x2, U_y1 U_y2, U_FF U_x1, U_FF U_y1}`
     (`5 = 2^2 + 1` QND settings, zero redundancy, `5 × 3 = 15`).
4. **Worked Two-Qubit Example Audit (`Eqs. 32–33`, pp. 7–8, `Erratum e002`)**:
   - Proves the exact `4 × 4` matrix expansion of Eq. (32) is purely real-symmetric
     (`ρ_12 = 1/32, ρ_13 = 3/20, ρ_14 = 1/8, ρ_23 = 0, ρ_24 = -3/20, ρ_34 = -1/32`), contradicting
     the complex entries printed in Eq. (33); furthermore Eq. (33) as printed is non-Hermitian
     (`ρ_34 = ρ_43 = -0.0313 + 0.0313 i ≠ conj(ρ_43)`).
5. **`N`-Qubit Setting-Count Resource Advantage (Sec. V, p. 8)**:
   - For all `N ≥ 2`, `2^N + 1 < 4^N - 1`, with exact saving `(2^N - 2)(2^N + 1)` over DP schemes.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace QatlibQuantumMeasurement.Papers.HighEffQST10

/-! ## Section 1: Driven Cavity & Dispersive QND Steady-State Spectra (Eqs. 8–9, 12–13, 23–24) -/

/-- **Eqs. (8a–8b) → Eq. (9) (p. 2)**:
Any steady-state solution `(n_ss, a_ss)` of the empty-cavity moment equations
`0 = -κ n_ss - 2 ǫ Im(a_ss)` and `0 = (i Δ_dr - κ/2) a_ss - i ǫ`
with `κ > 0`, `ǫ ≠ 0` satisfies the exact Lorentzian transmission formula
`n_ss / ǫ² = 1 / (Δ_dr² + (κ/2)²)`. -/
theorem empty_cavity_steady_state_eq9 {κ Δdr ε nss : ℝ} {ass : ℂ}
    (hκ : 0 < κ) (hε : ε ≠ 0)
    (h8a : -κ * nss - 2 * ε * ass.im = 0)
    (h8b : (Complex.I * (Δdr : ℂ) - ((κ / 2 : ℝ) : ℂ)) * ass - Complex.I * (ε : ℂ) = 0) :
    nss / ε ^ 2 = 1 / (Δdr ^ 2 + (κ / 2) ^ 2) := by
  have hre := congrArg Complex.re h8b
  have him := congrArg Complex.im h8b
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    Complex.zero_im, zero_mul, one_mul, mul_zero, sub_zero, zero_sub] at hre him
  have hden_pos : 0 < Δdr ^ 2 + (κ / 2) ^ 2 := by positivity
  have hden_ne : Δdr ^ 2 + (κ / 2) ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  -- From `hre`: `-Δdr * ass.im - (κ/2) * ass.re = 0`; from `him`: `Δdr * ass.re - (κ/2) * ass.im - ε = 0`:
  have haim : ass.im * (Δdr ^ 2 + (κ / 2) ^ 2) = -(ε * (κ / 2)) := by
    linear_combination -Δdr * hre - (κ / 2) * him
  have hnss : nss * (Δdr ^ 2 + (κ / 2) ^ 2) = ε ^ 2 := by
    have h1 : κ * (nss * (Δdr ^ 2 + (κ / 2) ^ 2) - ε ^ 2) = 0 := by
      linear_combination -(Δdr ^ 2 + (κ / 2) ^ 2) * h8a - 2 * ε * haim
    have h2 := (mul_eq_zero.mp h1).resolve_left hκ_ne
    linarith
  field_simp [hε, hden_ne]
  linarith

/-- Single-qubit steady-state normalized transmission formula of Eq. (13) (p. 3). -/
noncomputable def singleQubitTransmissionEq13 (κ γ1 Γ1 Δdr sz0 : ℝ) : ℝ :=
  (2 / κ) *
    (((κ / 2 + γ1) * (κ ^ 2 / 4 + γ1 * κ / 2 + Γ1 ^ 2 - Δdr ^ 2) +
      (Δdr + Γ1 * sz0) * (κ * Δdr + γ1 * Δdr + γ1 * Γ1)) /
     ((κ ^ 2 / 4 + γ1 * κ / 2 + Γ1 ^ 2 - Δdr ^ 2) ^ 2 +
      (κ * Δdr + γ1 * Δdr + γ1 * Γ1) ^ 2))

/-- **Eqs. (12a–12d) → Eq. (13) (p. 3)**:
1. Any steady-state solution `(n_ss, a_ss, asz_ss)` of the single-qubit dispersive moment
   equations `(12a–12c)` with `κ > 0`, `ε ≠ 0`, and nonvanishing denominator satisfies exact
   Eq. (13): `n_ss / ε² = singleQubitTransmissionEq13 κ γ1 Γ1 Δdr sz0`;
2. In the negligible-decay limit `γ_{1,1} = 0`, Eq. (13) splits cleanly into the exact two-peak
   Lorentzian mixture `|β_0|² L(Δ_dr - Γ_1) + |β_1|² L(Δ_dr + Γ_1)` with
   `|β_0|² = (1 + sz0)/2`, `|β_1|² = (1 - sz0)/2`;
3. Exact solution of the qubit population decay ODE `(12d)`:
   `f(t) = exp(-γ_{1,1} t) * (sz0 + 1) - 1` satisfies `f'(t) = -γ_{1,1} (f(t) + 1)` and `f(0) = sz0` (p. 3). -/
theorem single_qubit_steady_state_eq13 {κ γ1 Γ1 Δdr ε sz0 nss : ℝ} {ass asz : ℂ}
    (hκ : 0 < κ) (hε : ε ≠ 0)
    (hden : (κ ^ 2 / 4 + γ1 * κ / 2 + Γ1 ^ 2 - Δdr ^ 2) ^ 2 +
      (κ * Δdr + γ1 * Δdr + γ1 * Γ1) ^ 2 ≠ 0)
    (h12a : -κ * nss - 2 * ε * ass.im = 0)
    (h12b : (Complex.I * (Δdr : ℂ) - ((κ / 2 : ℝ) : ℂ)) * ass -
      Complex.I * (Γ1 : ℂ) * asz - Complex.I * (ε : ℂ) = 0)
    (h12c : (Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 : ℝ) : ℂ)) * asz -
      (Complex.I * (Γ1 : ℂ) + (γ1 : ℂ)) * ass - Complex.I * (ε : ℂ) * (sz0 : ℂ) = 0) :
    nss / ε ^ 2 = singleQubitTransmissionEq13 κ γ1 Γ1 Δdr sz0 ∧
    singleQubitTransmissionEq13 κ 0 Γ1 Δdr sz0 =
      ((1 + sz0) / 2) / ((Δdr - Γ1) ^ 2 + (κ / 2) ^ 2) +
      ((1 - sz0) / 2) / ((Δdr + Γ1) ^ 2 + (κ / 2) ^ 2) ∧
    (∀ t : ℝ, HasDerivAt (fun s => Real.exp (-γ1 * s) * (sz0 + 1) - 1)
      (-γ1 * ((Real.exp (-γ1 * t) * (sz0 + 1) - 1) + 1)) t) := by
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Solve the 2×2 complex system `(12b–12c)` for `ass` via Cramer's determinant:
    let D : ℂ := ((κ ^ 2 / 4 + γ1 * κ / 2 + Γ1 ^ 2 - Δdr ^ 2 : ℝ) : ℂ) -
      Complex.I * ((κ * Δdr + γ1 * Δdr + γ1 * Γ1 : ℝ) : ℂ)
    let N : ℂ := Complex.I * (ε : ℂ) *
      ((Complex.I * (Δdr + Γ1 * sz0 : ℝ) - ((κ / 2 + γ1 : ℝ) : ℂ)))
    have hcramer : D * ass = N := by
      -- Eliminate `asz` using `(i Δdr - κ/2 - γ1) * (12b) + i Γ1 * (12c) = 0`:
      have helim : (Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 : ℝ) : ℂ)) *
          ((Complex.I * (Δdr : ℂ) - ((κ / 2 : ℝ) : ℂ)) * ass -
            Complex.I * (Γ1 : ℂ) * asz - Complex.I * (ε : ℂ)) +
          Complex.I * (Γ1 : ℂ) *
          ((Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 : ℝ) : ℂ)) * asz -
            (Complex.I * (Γ1 : ℂ) + (γ1 : ℂ)) * ass - Complex.I * (ε : ℂ) * (sz0 : ℂ)) = 0 := by
        rw [h12b, h12c]; ring
      dsimp only [D, N]
      push_cast at helim ⊢
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination helim + (ass * (Γ1 : ℂ) ^ 2 - ass * (Δdr : ℂ) ^ 2) * (by rw [hI2]; ring : Complex.I ^ 2 + 1 = 0)
    -- Multiply `D * ass = N` by `star D` to get real denominator `|D|²`:
    let dr : ℝ := κ ^ 2 / 4 + γ1 * κ / 2 + Γ1 ^ 2 - Δdr ^ 2
    let di : ℝ := κ * Δdr + γ1 * Δdr + γ1 * Γ1
    have hre := congrArg Complex.re hcramer
    have him := congrArg Complex.im hcramer
    simp only [D, N, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, mul_zero, sub_zero, zero_sub] at hre him
    have haim : ass.im * (dr ^ 2 + di ^ 2) =
        -ε * ((κ / 2 + γ1) * dr + (Δdr + Γ1 * sz0) * di) := by
      dsimp only [dr, di] at *
      linear_combination di * hre + dr * him
    have hnss : nss * (dr ^ 2 + di ^ 2) * κ =
        2 * ε ^ 2 * ((κ / 2 + γ1) * dr + (Δdr + Γ1 * sz0) * di) := by
      linear_combination -(dr ^ 2 + di ^ 2) * h12a - 2 * ε * haim
    unfold singleQubitTransmissionEq13
    change nss / ε ^ 2 = (2 / κ) * (((κ / 2 + γ1) * dr + (Δdr + Γ1 * sz0) * di) / (dr ^ 2 + di ^ 2))
    have hden' : dr ^ 2 + di ^ 2 ≠ 0 := hden
    field_simp [hε, hκ_ne, hden']
    linarith
  · -- Part 2: Zero-decay `γ1 = 0` two-Lorentzian decomposition:
    unfold singleQubitTransmissionEq13
    have hd1 : (Δdr - Γ1) ^ 2 + (κ / 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hd2 : (Δdr + Γ1) ^ 2 + (κ / 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hfac : (κ ^ 2 / 4 + 0 * κ / 2 + Γ1 ^ 2 - Δdr ^ 2) ^ 2 + (κ * Δdr + 0 * Δdr + 0 * Γ1) ^ 2 =
        ((Δdr - Γ1) ^ 2 + (κ / 2) ^ 2) * ((Δdr + Γ1) ^ 2 + (κ / 2) ^ 2) := by ring
    rw [hfac]
    field_simp [hκ_ne, hd1, hd2]
    ring
  · -- Part 3: Exact solution of Eq. (12d):
    intro t
    have h1 : HasDerivAt (fun s => -γ1 * s) (-γ1) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ1)
    have h2 : HasDerivAt (fun s => Real.exp (-γ1 * s)) (Real.exp (-γ1 * t) * (-γ1)) t :=
      h1.exp
    have h3 : HasDerivAt (fun s => Real.exp (-γ1 * s) * (sz0 + 1) - 1)
        (Real.exp (-γ1 * t) * (-γ1) * (sz0 + 1)) t :=
      (h2.mul_const (sz0 + 1)).sub_const 1
    convert h3 using 1
    ring

/-- Two-qubit steady-state complex numerator & denominator of Eq. (24) (p. 6). -/
noncomputable def twoQubitTransmissionEq24 (κ γ1 γ2 Γ1 Γ2 Δdr G1 G2 G12 : ℝ) : ℝ :=
  let A : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 : ℝ) : ℂ)
  let B1 : ℂ := Complex.I * (Γ1 : ℂ)
  let B2 : ℂ := Complex.I * (Γ2 : ℂ)
  let D1 : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 : ℝ) : ℂ)
  let D2 : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 + γ2 : ℝ) : ℂ)
  let E1 : ℂ := Complex.I * (Γ1 : ℂ) + (γ1 : ℂ)
  let E2 : ℂ := Complex.I * (Γ2 : ℂ) + (γ2 : ℂ)
  let F : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 + γ2 : ℝ) : ℂ)
  let num : ℂ :=
    F * (B1 * D2 * (G1 : ℂ) + B2 * D1 * (G2 : ℂ) + D1 * D2) +
    B1 * B2 * ((G12 : ℂ) * (D1 + D2) + E1 * (G2 : ℂ) + E2 * (G1 : ℂ)) -
    (B1 * E1 * (D1 + B1 * (G1 : ℂ)) + B2 * E2 * (D2 + B2 * (G2 : ℂ)))
  let den : ℂ :=
    B1 * E1 * (D2 * F + D1 * A) + B2 * E2 * (D1 * F + D2 * A) -
    (B1 * E1 - B2 * E2) ^ 2 - A * D1 * D2 * F
  (2 / κ) * (num / den).re

/-- **Eqs. (23a–23e) → Eq. (24) (pp. 5–6)**:
1. Any steady-state solution `(n_ss, a_ss, x1, x2, x12)` of the 4×4 two-qubit dispersive moment
   system `(23a–23e)` with `κ > 0`, `ǫ ≠ 0`, and nonvanishing denominator satisfies exact Eq. (24):
   `n_ss / ǫ² = twoQubitTransmissionEq24 κ γ1 γ2 Γ1 Γ2 Δdr G1 G2 G12`;
2. In the negligible-decay limit `γ_{1,1} = γ_{1,2} = 0`, Eq. (24) splits cleanly into the exact
   4-Lorentzian transmission spectrum centered at shifts `-Γ_1 - Γ_2`, `-Γ_1 + Γ_2`, `+Γ_1 - Γ_2`,
   `+Γ_1 + Γ_2` weighted by the computational-basis populations
   `|α_1|² = (1 + G1 + G2 + G12)/4`, `|α_2|² = (1 + G1 - G2 - G12)/4`,
   `|α_3|² = (1 - G1 + G2 - G12)/4`, `|α_4|² = (1 - G1 - G2 + G12)/4`. -/
theorem two_qubit_steady_state_eq24 {κ γ1 γ2 Γ1 Γ2 Δdr ε G1 G2 G12 nss : ℝ}
    {ass x1 x2 x12 : ℂ} (hκ : 0 < κ) (hε : ε ≠ 0)
    (h23a : -κ * nss - 2 * ε * ass.im = 0)
    (h23b : (Complex.I * (Δdr : ℂ) - ((κ / 2 : ℝ) : ℂ)) * ass -
      Complex.I * (Γ1 : ℂ) * x1 - Complex.I * (Γ2 : ℂ) * x2 - Complex.I * (ε : ℂ) = 0)
    (h23c : (Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 : ℝ) : ℂ)) * x1 -
      (Complex.I * (Γ1 : ℂ) + (γ1 : ℂ)) * ass - Complex.I * (Γ2 : ℂ) * x12 -
      Complex.I * (ε : ℂ) * (G1 : ℂ) = 0)
    (h23d : (Complex.I * (Δdr : ℂ) - ((κ / 2 + γ2 : ℝ) : ℂ)) * x2 -
      (Complex.I * (Γ2 : ℂ) + (γ2 : ℂ)) * ass - Complex.I * (Γ1 : ℂ) * x12 -
      Complex.I * (ε : ℂ) * (G2 : ℂ) = 0)
    (h23e : (Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 + γ2 : ℝ) : ℂ)) * x12 -
      (Complex.I * (Γ2 : ℂ) + (γ2 : ℂ)) * x1 - (Complex.I * (Γ1 : ℂ) + (γ1 : ℂ)) * x2 -
      Complex.I * (ε : ℂ) * (G12 : ℂ) = 0)
    (hden :
      let A : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 : ℝ) : ℂ)
      let B1 : ℂ := Complex.I * (Γ1 : ℂ)
      let B2 : ℂ := Complex.I * (Γ2 : ℂ)
      let D1 : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 : ℝ) : ℂ)
      let D2 : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 + γ2 : ℝ) : ℂ)
      let E1 : ℂ := Complex.I * (Γ1 : ℂ) + (γ1 : ℂ)
      let E2 : ℂ := Complex.I * (Γ2 : ℂ) + (γ2 : ℂ)
      let F : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 + γ2 : ℝ) : ℂ)
      B1 * E1 * (D2 * F + D1 * A) + B2 * E2 * (D1 * F + D2 * A) -
        (B1 * E1 - B2 * E2) ^ 2 - A * D1 * D2 * F ≠ 0) :
    nss / ε ^ 2 = twoQubitTransmissionEq24 κ γ1 γ2 Γ1 Γ2 Δdr G1 G2 G12 ∧
    twoQubitTransmissionEq24 κ 0 0 Γ1 Γ2 Δdr G1 G2 G12 =
      ((1 + G1 + G2 + G12) / 4) / ((Δdr - Γ1 - Γ2) ^ 2 + (κ / 2) ^ 2) +
      ((1 + G1 - G2 - G12) / 4) / ((Δdr - Γ1 + Γ2) ^ 2 + (κ / 2) ^ 2) +
      ((1 - G1 + G2 - G12) / 4) / ((Δdr + Γ1 - Γ2) ^ 2 + (κ / 2) ^ 2) +
      ((1 - G1 - G2 + G12) / 4) / ((Δdr + Γ1 + Γ2) ^ 2 + (κ / 2) ^ 2) := by
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  refine ⟨?_, ?_⟩
  · -- Part 1: Direct cofactor elimination of `(x1, x2, x12)` from `(23b–23e)` gives `den * ass = -i ε * num`:
    let A : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 : ℝ) : ℂ)
    let B1 : ℂ := Complex.I * (Γ1 : ℂ)
    let B2 : ℂ := Complex.I * (Γ2 : ℂ)
    let D1 : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 : ℝ) : ℂ)
    let D2 : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 + γ2 : ℝ) : ℂ)
    let E1 : ℂ := Complex.I * (Γ1 : ℂ) + (γ1 : ℂ)
    let E2 : ℂ := Complex.I * (Γ2 : ℂ) + (γ2 : ℂ)
    let F : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 + γ1 + γ2 : ℝ) : ℂ)
    let num : ℂ :=
      F * (B1 * D2 * (G1 : ℂ) + B2 * D1 * (G2 : ℂ) + D1 * D2) +
      B1 * B2 * ((G12 : ℂ) * (D1 + D2) + E1 * (G2 : ℂ) + E2 * (G1 : ℂ)) -
      (B1 * E1 * (D1 + B1 * (G1 : ℂ)) + B2 * E2 * (D2 + B2 * (G2 : ℂ)))
    let den : ℂ :=
      B1 * E1 * (D2 * F + D1 * A) + B2 * E2 * (D1 * F + D2 * A) -
      (B1 * E1 - B2 * E2) ^ 2 - A * D1 * D2 * F
    -- Cofactor linear combination of rows `(23b, 23c, 23d, 23e)` with coefficients
    -- `c0 = B1*E1*D1 + B2*E2*D2 - D1*D2*F`, `c1 = -B1*D2*F + B1*B1*E1 - B1*B2*E2`,
    -- `c2 = -B2*D1*F + B2*B2*E2 - B1*B2*E1`, `c3 = -B1*B2*(D1 + D2)`:
    have hcramer : den * ass = -(Complex.I * (ε : ℂ)) * num := by
      have hlin : (B1 * E1 * D1 + B2 * E2 * D2 - D1 * D2 * F) *
            (A * ass - B1 * x1 - B2 * x2 - Complex.I * (ε : ℂ)) +
          (-B1 * D2 * F + B1 * B1 * E1 - B1 * B2 * E2) *
            (D1 * x1 - E1 * ass - B2 * x12 - Complex.I * (ε : ℂ) * (G1 : ℂ)) +
          (-B2 * D1 * F + B2 * B2 * E2 - B1 * B2 * E1) *
            (D2 * x2 - E2 * ass - B1 * x12 - Complex.I * (ε : ℂ) * (G2 : ℂ)) +
          (-B1 * B2 * (D1 + D2)) *
            (F * x12 - E2 * x1 - E1 * x2 - Complex.I * (ε : ℂ) * (G12 : ℂ)) = 0 := by
        rw [show A * ass - B1 * x1 - B2 * x2 - Complex.I * (ε : ℂ) = 0 from h23b,
          show D1 * x1 - E1 * ass - B2 * x12 - Complex.I * (ε : ℂ) * (G1 : ℂ) = 0 from h23c,
          show D2 * x2 - E2 * ass - B1 * x12 - Complex.I * (ε : ℂ) * (G2 : ℂ) = 0 from h23d,
          show F * x12 - E2 * x1 - E1 * x2 - Complex.I * (ε : ℂ) * (G12 : ℂ) = 0 from h23e]
        ring
      dsimp only [den, num]
      linear_combination hlin
    have hass : ass = -(Complex.I * (ε : ℂ)) * (num / den) := by
      have h1 : den * (ass + Complex.I * (ε : ℂ) * (num / den)) = 0 := by
        have hden_ne : den ≠ 0 := hden
        calc den * (ass + Complex.I * (ε : ℂ) * (num / den))
            = den * ass + Complex.I * (ε : ℂ) * (den * (num / den)) := by ring
          _ = den * ass + Complex.I * (ε : ℂ) * num := by rw [mul_div_cancel₀ _ hden_ne]
          _ = 0 := by linear_combination hcramer
      have h2 := (mul_eq_zero.mp h1).resolve_left hden
      linear_combination h2
    have him : ass.im = -ε * (num / den).re := by
      rw [hass]
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    unfold twoQubitTransmissionEq24
    change nss / ε ^ 2 = (2 / κ) * (num / den).re
    have hnss : κ * nss = 2 * ε ^ 2 * (num / den).re := by
      linear_combination -h23a - 2 * ε * him
    field_simp [hε, hκ_ne]
    linarith
  · -- Part 2: Zero-decay `γ1 = γ2 = 0` exact 4-Lorentzian decomposition:
    unfold twoQubitTransmissionEq24
    let z1 : ℂ := Complex.I * ((Δdr - Γ1 - Γ2 : ℝ) : ℂ) - ((κ / 2 : ℝ) : ℂ)
    let z2 : ℂ := Complex.I * ((Δdr - Γ1 + Γ2 : ℝ) : ℂ) - ((κ / 2 : ℝ) : ℂ)
    let z3 : ℂ := Complex.I * ((Δdr + Γ1 - Γ2 : ℝ) : ℂ) - ((κ / 2 : ℝ) : ℂ)
    let z4 : ℂ := Complex.I * ((Δdr + Γ1 + Γ2 : ℝ) : ℂ) - ((κ / 2 : ℝ) : ℂ)
    have hz_ne : ∀ d : ℝ, Complex.I * (d : ℂ) - ((κ / 2 : ℝ) : ℂ) ≠ 0 := fun d h => by
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero] at hre
      linarith
    have hz1 : z1 ≠ 0 := hz_ne _
    have hz2 : z2 ≠ 0 := hz_ne _
    have hz3 : z3 ≠ 0 := hz_ne _
    have hz4 : z4 ≠ 0 := hz_ne _
    have hre_inv : ∀ d : ℝ,
        (-(1 / (Complex.I * (d : ℂ) - ((κ / 2 : ℝ) : ℂ)))).re =
        (κ / 2) / (d ^ 2 + (κ / 2) ^ 2) := fun d => by
      have hne : Complex.I * (d : ℂ) - ((κ / 2 : ℝ) : ℂ) ≠ 0 := hz_ne d
      have hmul : (Complex.I * (d : ℂ) - ((κ / 2 : ℝ) : ℂ)) *
          (-Complex.I * (d : ℂ) - ((κ / 2 : ℝ) : ℂ)) = ((d ^ 2 + (κ / 2) ^ 2 : ℝ) : ℂ) := by
        push_cast
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -(d : ℂ) ^ 2 * (by rw [hI2]; ring : Complex.I ^ 2 + 1 = 0)
      have hdiv : -(1 / (Complex.I * (d : ℂ) - ((κ / 2 : ℝ) : ℂ))) =
          (Complex.I * (d : ℂ) + ((κ / 2 : ℝ) : ℂ)) / ((d ^ 2 + (κ / 2) ^ 2 : ℝ) : ℂ) := by
        have hdenC : ((d ^ 2 + (κ / 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (by positivity : 0 < d ^ 2 + (κ / 2) ^ 2)
        rw [eq_div_iff hdenC, ← hmul, neg_mul, div_mul_eq_mul_div, one_mul,
          mul_div_cancel_left₀ _ hne]
        ring
      rw [hdiv, Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add]
    -- Complex partial-fraction identity `num / den = -(|α1|²/z1 + |α2|²/z2 + |α3|²/z3 + |α4|²/z4)`:
    set A0 : ℂ := Complex.I * (Δdr : ℂ) - ((κ / 2 : ℝ) : ℂ)
    set B1 : ℂ := Complex.I * (Γ1 : ℂ)
    set B2 : ℂ := Complex.I * (Γ2 : ℂ)
    have hden_fac :
        B1 * (B1 + (0 : ℂ)) * (A0 * A0 + A0 * A0) + B2 * (B2 + (0 : ℂ)) * (A0 * A0 + A0 * A0) -
        (B1 * (B1 + (0 : ℂ)) - B2 * (B2 + (0 : ℂ))) ^ 2 - A0 * A0 * A0 * A0 =
        -(z1 * z2 * z3 * z4) := by
      dsimp only [z1, z2, z3, z4, A0, B1, B2]
      push_cast; ring
    have hnum_pf :
        (A0 * (B1 * A0 * (G1 : ℂ) + B2 * A0 * (G2 : ℂ) + A0 * A0) +
          B1 * B2 * ((G12 : ℂ) * (A0 + A0) + (B1 + 0) * (G2 : ℂ) + (B2 + 0) * (G1 : ℂ)) -
          (B1 * (B1 + 0) * (A0 + B1 * (G1 : ℂ)) + B2 * (B2 + 0) * (A0 + B2 * (G2 : ℂ)))) /
        (B1 * (B1 + 0) * (A0 * A0 + A0 * A0) + B2 * (B2 + 0) * (A0 * A0 + A0 * A0) -
          (B1 * (B1 + 0) - B2 * (B2 + 0)) ^ 2 - A0 * A0 * A0 * A0) =
        (((1 + G1 + G2 + G12) / 4 : ℝ) : ℂ) * (-(1 / z1)) +
        (((1 + G1 - G2 - G12) / 4 : ℝ) : ℂ) * (-(1 / z2)) +
        (((1 - G1 + G2 - G12) / 4 : ℝ) : ℂ) * (-(1 / z3)) +
        (((1 - G1 - G2 + G12) / 4 : ℝ) : ℂ) * (-(1 / z4)) := by
      rw [hden_fac]
      have hprod_ne : -(z1 * z2 * z3 * z4) ≠ 0 := by
        simp [hz1, hz2, hz3, hz4]
      field_simp [hprod_ne, hz1, hz2, hz3, hz4]
      dsimp only [z1, z2, z3, z4, A0, B1, B2]
      push_cast; ring
    simp only [add_zero, Complex.ofReal_zero]
    have hnum_pf' :
        (A0 * (B1 * A0 * (G1 : ℂ) + B2 * A0 * (G2 : ℂ) + A0 * A0) +
          B1 * B2 * ((G12 : ℂ) * (A0 + A0) + B1 * (G2 : ℂ) + B2 * (G1 : ℂ)) -
          (B1 * B1 * (A0 + B1 * (G1 : ℂ)) + B2 * B2 * (A0 + B2 * (G2 : ℂ)))) /
        (B1 * B1 * (A0 * A0 + A0 * A0) + B2 * B2 * (A0 * A0 + A0 * A0) -
          (B1 * B1 - B2 * B2) ^ 2 - A0 * A0 * A0 * A0) =
        (((1 + G1 + G2 + G12) / 4 : ℝ) : ℂ) * (-(1 / z1)) +
        (((1 + G1 - G2 - G12) / 4 : ℝ) : ℂ) * (-(1 / z2)) +
        (((1 - G1 + G2 - G12) / 4 : ℝ) : ℂ) * (-(1 / z3)) +
        (((1 - G1 - G2 + G12) / 4 : ℝ) : ℂ) * (-(1 / z4)) := by
      simpa only [add_zero] using hnum_pf
    rw [hnum_pf']
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, z1, z2, z3, z4, hre_inv]
    field_simp [hκ_ne]

/-! ## Section 2: Pauli Operators, Exact Gate Synthesis & Two-Qubit FLICFORQ Gate (Eqs. 16–17, 26–31) -/

/-- Single-qubit Pauli matrices `σ_0 = I, σ_1 = X, σ_2 = Y, σ_3 = Z`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Two-qubit Kronecker product `(A ⊗ B)` indexed on `Fin 4` in basis `|00⟩, |01⟩, |10⟩, |11⟩`
matching Eq. (25)–(26) (`|1⟩_2 = |00⟩, |2⟩_2 = |01⟩, |3⟩_2 = |10⟩, |4⟩_2 = |11⟩`). -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
    B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Two-qubit Pauli basis matrix `σ_m ⊗ σ_n` (`m, n ∈ {0, 1, 2, 3}` for `I, X, Y, Z`). -/
def pauli2 (m n : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  kron2 (pauliMat m) (pauliMat n)

/-- Matrix exponential `exp(i θ P) = cos θ • I + i sin θ • P` for any Hermitian involution `P`
(`Pᴴ = P`, `P² = 1`). -/
noncomputable def expPauli {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Real.cos θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • P

/-- Basic algebraic laws for `expPauli θ P` when `Pᴴ = P` and `P² = 1`:
unitarity `U * Uᴴ = 1`, `Uᴴ * U = 1`, and group law `exp(i θ₁ P) exp(i θ₂ P) = exp(i (θ₁ + θ₂) P)`. -/
theorem expPauli_unitary_and_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hP2 : P * P = 1) (θ₁ θ₂ : ℝ) :
    expPauli θ₁ P * (expPauli θ₁ P)ᴴ = 1 ∧
    (expPauli θ₁ P)ᴴ * expPauli θ₁ P = 1 ∧
    expPauli θ₁ P * expPauli θ₂ P = expPauli (θ₁ + θ₂) P := by
  have hconj : (expPauli θ₁ P)ᴴ = expPauli (-θ₁) P := by
    unfold expPauli
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hPh, Real.cos_neg, Real.sin_neg]
    simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.ofReal_neg,
      neg_mul, mul_neg]
  have hmul : ∀ α β : ℝ, expPauli α P * expPauli β P = expPauli (α + β) P := by
    intro α β
    unfold expPauli
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hP2]
    rw [Real.cos_add, Real.sin_add]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((Real.sin α : ℂ) * (Real.sin β : ℂ) * (1 : Matrix ι ι ℂ) a b) *
      (by rw [hI2]; ring : Complex.I ^ 2 + 1 = 0)
  have h0 : expPauli 0 P = 1 := by
    unfold expPauli; simp [Real.cos_zero, Real.sin_zero]
  refine ⟨?_, ?_, hmul θ₁ θ₂⟩
  · rw [hconj, hmul, add_neg_cancel, h0]
  · rw [hconj, hmul, neg_add_cancel, h0]

/-- Single-qubit tomography gates `U_x = exp(iπσ_x/4)`, `U_y = exp(iπσ_y/4)`, `U_z = exp(iπσ_z/4)`
(Sec. III.B, p. 4). -/
noncomputable def gateUx : Matrix (Fin 2) (Fin 2) ℂ := expPauli (Real.pi / 4) (pauliMat 1)
noncomputable def gateUy : Matrix (Fin 2) (Fin 2) ℂ := expPauli (Real.pi / 4) (pauliMat 2)
noncomputable def gateUz : Matrix (Fin 2) (Fin 2) ℂ := expPauli (Real.pi / 4) (pauliMat 3)

/-- **Sec. III.B Single-Qubit Conjugation (`Eqs. 16–17`) & Gate Decomposition (`p. 4`)**:
1. Exact matrix conjugation `U_x1 ρ_1 U_x1†` matches Eq. (16) entry-for-entry;
2. Exact matrix conjugation `U_y1 ρ_1 U_y1†` matches Eq. (17) entry-for-entry;
3. Exact circuit synthesis `U_y1 = exp(iπσ_z/4) exp(i3πσ_x/4) exp(i3πσ_z/4)` (p. 4). -/
theorem single_qubit_gates_eq16_eq17_and_decomp (r : BlochVector) :
    let ρ1 : Matrix (Fin 2) (Fin 2) ℂ :=
      ((2 : ℂ)⁻¹) • (pauliMat 0 + (r.rx : ℂ) • pauliMat 1 + (r.ry : ℂ) • pauliMat 2 + (r.rz : ℂ) • pauliMat 3)
    gateUx * ρ1 * gateUxᴴ =
      ((2 : ℂ)⁻¹) • !![((1 - r.ry : ℝ) : ℂ), (r.rx : ℂ) - Complex.I * (r.rz : ℂ);
                       (r.rx : ℂ) + Complex.I * (r.rz : ℂ), ((1 + r.ry : ℝ) : ℂ)] ∧
    gateUy * ρ1 * gateUyᴴ =
      ((2 : ℂ)⁻¹) • !![((1 + r.rx : ℝ) : ℂ), -(r.rz : ℂ) - Complex.I * (r.ry : ℂ);
                       -(r.rz : ℂ) + Complex.I * (r.ry : ℂ), ((1 - r.rx : ℝ) : ℂ)] ∧
    gateUy = expPauli (Real.pi / 4) (pauliMat 3) * expPauli (3 * Real.pi / 4) (pauliMat 1) *
      expPauli (3 * Real.pi / 4) (pauliMat 3) := by
  intro ρ1
  have hcos3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [hI2]; ring
  have hstar2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gateUx, expPauli, ρ1, pauliMat, Real.cos_pi_div_four, Real.sin_pi_div_four,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hstar2] <;>
      grind [Complex.I_sq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gateUy, expPauli, ρ1, pauliMat, Real.cos_pi_div_four, Real.sin_pi_div_four,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hstar2] <;>
      grind [Complex.I_sq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gateUy, expPauli, pauliMat, Real.cos_pi_div_four, Real.sin_pi_div_four,
        hcos3, hsin3, Matrix.mul_apply, Fin.sum_univ_two] <;>
      grind [Complex.I_sq]

/-- Two-qubit FLICFORQ entangling gate `U_FF = exp(iπ(σ_y⊗σ_y + σ_z⊗σ_z)/4)` (Eq. 29, p. 7).
Since `σ_y⊗σ_y` and `σ_z⊗σ_z` commute, `U_FF = exp(iπ σ_y⊗σ_y / 4) * exp(iπ σ_z⊗σ_z / 4)`. -/
noncomputable def gateUFF : Matrix (Fin 4) (Fin 4) ℂ :=
  expPauli (Real.pi / 4) (pauli2 2 2) * expPauli (Real.pi / 4) (pauli2 3 3)

/-- Single-qubit gates lifted to qubit 1 or qubit 2 of the two-qubit Hilbert space. -/
noncomputable def gateUx1 : Matrix (Fin 4) (Fin 4) ℂ := kron2 gateUx (pauliMat 0)
noncomputable def gateUy1 : Matrix (Fin 4) (Fin 4) ℂ := kron2 gateUy (pauliMat 0)
noncomputable def gateUz1 : Matrix (Fin 4) (Fin 4) ℂ := kron2 gateUz (pauliMat 0)
noncomputable def gateUx2 : Matrix (Fin 4) (Fin 4) ℂ := kron2 (pauliMat 0) gateUx
noncomputable def gateUy2 : Matrix (Fin 4) (Fin 4) ℂ := kron2 (pauliMat 0) gateUy
noncomputable def gateUz2 : Matrix (Fin 4) (Fin 4) ℂ := kron2 (pauliMat 0) gateUz

private lemma kron2_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private lemma kron2_conj (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron2 A B)ᴴ = kron2 Aᴴ Bᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kron2, Matrix.conjTranspose_apply]

private lemma kron2_trace (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron2 A B).trace = A.trace * B.trace := by
  simp [Matrix.trace, Matrix.diag_apply, kron2, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

private lemma pauliMat_mul_trace (m a : Fin 4) :
    (pauliMat m * pauliMat a).trace = if m = a then (2 : ℂ) else 0 := by
  fin_cases m <;> fin_cases a <;>
    simp [Matrix.trace, Matrix.diag_apply, pauliMat, Fin.sum_univ_two] <;>
    grind [Complex.I_sq]

private lemma pauliMat_sq (m : Fin 4) : pauliMat m * pauliMat m = pauliMat 0 := by
  fin_cases m <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two])

private lemma pauliMat_herm (m : Fin 4) : (pauliMat m)ᴴ = pauliMat m := by
  fin_cases m <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.conjTranspose_apply])

private lemma gateUFF_matrix_form :
    gateUFF = ((2 : ℂ)⁻¹) •
      !![1 + Complex.I, 0, 0, 1 - Complex.I;
         0, 1 - Complex.I, 1 + Complex.I, 0;
         0, 1 + Complex.I, 1 - Complex.I, 0;
         1 - Complex.I, 0, 0, 1 + Complex.I] := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gateUFF, expPauli, pauli2, kron2, pauliMat, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Matrix.mul_apply, Fin.sum_univ_four] <;>
    grind [Complex.I_sq]

/-- Exact closed form and unitarity of the FLICFORQ gate `U_FF` (Eq. 29, p. 7):
`U_FF = (1/2) (I + σ_x⊗σ_x + i σ_y⊗σ_y + i σ_z⊗σ_z)` and `U_FF * U_FF† = U_FF† * U_FF = 1`. -/
theorem gateUFF_explicit_and_unitary :
    gateUFF = ((2 : ℂ)⁻¹) • (pauli2 0 0 + pauli2 1 1 + Complex.I • pauli2 2 2 + Complex.I • pauli2 3 3) ∧
    gateUFF * gateUFFᴴ = 1 ∧ gateUFFᴴ * gateUFF = 1 := by
  have hstar2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  have hexp : gateUFF =
      ((2 : ℂ)⁻¹) • (pauli2 0 0 + pauli2 1 1 + Complex.I • pauli2 2 2 + Complex.I • pauli2 3 3) := by
    rw [gateUFF_matrix_form]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli2, kron2, pauliMat] <;> grind [Complex.I_sq]
  refine ⟨hexp, ?_, ?_⟩
  · rw [gateUFF_matrix_form]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, hstar2] <;>
      grind [Complex.I_sq]
  · rw [gateUFF_matrix_form]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, hstar2] <;>
      grind [Complex.I_sq]

/-- Generic two-qubit density matrix `ρ_2 = (1/4) ∑_{m,n} r_{mn} (σ_m ⊗ σ_n)` (Eq. 26, p. 7). -/
noncomputable def twoQubitBlochState (r : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((4 : ℂ)⁻¹) • ∑ m : Fin 4, ∑ n : Fin 4, (r m n : ℂ) • pauli2 m n

/-- **Eq. (26) & Eq. (27) (p. 7)**:
1. The diagonal populations `(ρ_11, ρ_22, ρ_33, ρ_44)` of `twoQubitBlochState r` satisfy
   the Walsh–Hadamard inversion formulas Eq. (27) for `(r_00, r_0z, r_z0, r_zz)`;
2. More generally, for ANY unitary `W : Matrix (Fin 4) (Fin 4) ℂ`, the three Walsh–Hadamard
   contrasts of the diagonal of `W ρ_2 W†` equal `Tr((W† (σ_0⊗σ_z) W) ρ_2)`,
   `Tr((W† (σ_z⊗σ_0) W) ρ_2)`, and `Tr((W† (σ_z⊗σ_z) W) ρ_2)`;
3. Orthogonality of two-qubit Paulis: `Tr(pauli2 m n * twoQubitBlochState r) = r m n`. -/
theorem twoQubit_pauli_inversion_eq27 (r : Fin 4 → Fin 4 → ℝ) :
    let ρ := twoQubitBlochState r
    (ρ 0 0 + ρ 1 1 + ρ 2 2 + ρ 3 3 = (r 0 0 : ℂ)) ∧
    (ρ 0 0 - ρ 1 1 + ρ 2 2 - ρ 3 3 = (r 0 3 : ℂ)) ∧
    (ρ 0 0 + ρ 1 1 - ρ 2 2 - ρ 3 3 = (r 3 0 : ℂ)) ∧
    (ρ 0 0 - ρ 1 1 - ρ 2 2 + ρ 3 3 = (r 3 3 : ℂ)) ∧
    (∀ m n : Fin 4, (pauli2 m n * ρ).trace = (r m n : ℂ)) := by
  intro ρ
  have hdiag : ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
      (pauli2 0 0 * M).trace = M 0 0 + M 1 1 + M 2 2 + M 3 3 ∧
      (pauli2 0 3 * M).trace = M 0 0 - M 1 1 + M 2 2 - M 3 3 ∧
      (pauli2 3 0 * M).trace = M 0 0 + M 1 1 - M 2 2 - M 3 3 ∧
      (pauli2 3 3 * M).trace = M 0 0 - M 1 1 - M 2 2 + M 3 3 := fun M => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli2, kron2, pauliMat,
        Fin.sum_univ_four]
    · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli2, kron2, pauliMat,
        Fin.sum_univ_four]; ring
    · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli2, kron2, pauliMat,
        Fin.sum_univ_four]; ring
    · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli2, kron2, pauliMat,
        Fin.sum_univ_four]; ring
  have horth : ∀ m n : Fin 4, (pauli2 m n * ρ).trace = (r m n : ℂ) := by
    intro m n
    dsimp only [ρ, twoQubitBlochState]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
    have htr : ∀ a b : Fin 4, (pauli2 m n * pauli2 a b).trace =
        if m = a ∧ n = b then (4 : ℂ) else 0 := by
      intro a b
      rw [pauli2, pauli2, kron2_mul, kron2_trace, pauliMat_mul_trace, pauliMat_mul_trace]
      by_cases hm : m = a <;> by_cases hn : n = b <;> simp [hm, hn]
      norm_num
    have hinner : ∀ a : Fin 4, (pauli2 m n * ∑ b : Fin 4, (r a b : ℂ) • pauli2 a b).trace =
        if m = a then (4 : ℂ) * (r a n : ℂ) else 0 := by
      intro a
      rw [Matrix.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_eq_single n]
      · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr a n]
        by_cases hma : m = a
        · simp [hma]; ring
        · simp [hma]
      · intro b _ hbn
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr a b]
        simp [Ne.symm hbn]
      · intro h; exact absurd (Finset.mem_univ n) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]; ring
    · intro a _ ham; simp [Ne.symm ham]
    · intro h; exact absurd (Finset.mem_univ m) h
  refine ⟨?_, ?_, ?_, ?_, horth⟩
  · rw [← (hdiag ρ).1, horth 0 0]
  · rw [← (hdiag ρ).2.1, horth 0 3]
  · rw [← (hdiag ρ).2.2.1, horth 3 0]
  · rw [← (hdiag ρ).2.2.2, horth 3 3]

/-! ## Section 3: Exact Heisenberg Actions, Eqs. (30)–(31), Table I Audit (`e001`) & Optimal 5-Setting MUB -/

private lemma uff_heisenberg_a :
    gateUFFᴴ * pauli2 0 3 * gateUFF = pauli2 2 1 ∧
    gateUFFᴴ * pauli2 3 0 * gateUFF = pauli2 1 2 ∧
    gateUFFᴴ * pauli2 3 3 * gateUFF = pauli2 3 3 := by
  have hstar2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [gateUFF_matrix_form]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli2, kron2, pauliMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, hstar2] <;>
      grind [Complex.I_sq]

private lemma uff_heisenberg_b :
    gateUFFᴴ * pauli2 0 1 * gateUFF = pauli2 1 0 ∧
    gateUFFᴴ * pauli2 1 0 * gateUFF = pauli2 0 1 ∧
    gateUFFᴴ * pauli2 0 2 * gateUFF = -pauli2 3 1 := by
  have hstar2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [gateUFF_matrix_form]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli2, kron2, pauliMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, hstar2] <;>
      grind [Complex.I_sq]

private lemma uff_heisenberg_c :
    gateUFFᴴ * pauli2 2 0 * gateUFF = -pauli2 1 3 ∧
    gateUFFᴴ * pauli2 1 3 * gateUFF = pauli2 2 0 ∧
    gateUFFᴴ * pauli2 3 1 * gateUFF = pauli2 0 2 := by
  have hstar2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [gateUFF_matrix_form]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli2, kron2, pauliMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, hstar2] <;>
      grind [Complex.I_sq]

private lemma uff_heisenberg_d :
    gateUFFᴴ * pauli2 2 3 * gateUFF = pauli2 3 2 ∧
    gateUFFᴴ * pauli2 3 2 * gateUFF = pauli2 2 3 := by
  have hstar2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  refine ⟨?_, ?_⟩ <;>
  · rw [gateUFF_matrix_form]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli2, kron2, pauliMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, hstar2] <;>
      grind [Complex.I_sq]

/-- Exact Heisenberg-picture action `W† (σ_a ⊗ σ_b) W` for every single-qubit and two-qubit
operation appearing in Table I, the corrected 6-setting protocol, and the optimal 5-setting MUB
protocol (pp. 7–8 of arXiv:1009.4252v1). -/
theorem twoQubit_gate_heisenberg_actions :
    let W_UFF_Ux1 := gateUFF * gateUx1
    let W_UFF_Uy1 := gateUFF * gateUy1
    let W_UFF_Uz1 := gateUFF * gateUz1
    let W_table5  := gateUy1 * gateUz1 * gateUFF
    let W_table6  := gateUy2 * gateUz2 * gateUFF
    let W_fix5    := gateUy1 * gateUFF
    let W_fix6    := gateUy2 * gateUFF
    let W_Ux1Ux2  := gateUx1 * gateUx2
    let W_Uy1Uy2  := gateUy1 * gateUy2
    -- Row 2 (`UFF * Ux1`): measures `{r_zx, r_xy, -r_yz}` (Eqs. 30–31):
    (W_UFF_Ux1ᴴ * pauli2 0 3 * W_UFF_Ux1 = pauli2 3 1 ∧
     W_UFF_Ux1ᴴ * pauli2 3 0 * W_UFF_Ux1 = pauli2 1 2 ∧
     W_UFF_Ux1ᴴ * pauli2 3 3 * W_UFF_Ux1 = -pauli2 2 3) ∧
    -- Row 3 (`UFF * Uy1`): measures `{r_yx, -r_zy, r_xz}`:
    (W_UFF_Uy1ᴴ * pauli2 0 3 * W_UFF_Uy1 = pauli2 2 1 ∧
     W_UFF_Uy1ᴴ * pauli2 3 0 * W_UFF_Uy1 = -pauli2 3 2 ∧
     W_UFF_Uy1ᴴ * pauli2 3 3 * W_UFF_Uy1 = pauli2 1 3) ∧
    -- Row 4 (`UFF * Uz1`): measures `{-r_xx, r_yy, r_zz}`:
    (W_UFF_Uz1ᴴ * pauli2 0 3 * W_UFF_Uz1 = -pauli2 1 1 ∧
     W_UFF_Uz1ᴴ * pauli2 3 0 * W_UFF_Uz1 = pauli2 2 2 ∧
     W_UFF_Uz1ᴴ * pauli2 3 3 * W_UFF_Uz1 = pauli2 3 3) ∧
    -- Row 5 as printed in Table I (`Uy1 * Uz1 * UFF`): measures `{r_yx, -r_xz, r_zy}` (DUPLICATES Row 3!):
    (W_table5ᴴ * pauli2 0 3 * W_table5 = pauli2 2 1 ∧
     W_table5ᴴ * pauli2 3 0 * W_table5 = -pauli2 1 3 ∧
     W_table5ᴴ * pauli2 3 3 * W_table5 = pauli2 3 2) ∧
    -- Row 6 as printed in Table I (`Uy2 * Uz2 * UFF`): measures `{-r_zx, r_xy, r_yz}` (DUPLICATES Row 2!):
    (W_table6ᴴ * pauli2 0 3 * W_table6 = -pauli2 3 1 ∧
     W_table6ᴴ * pauli2 3 0 * W_table6 = pauli2 1 2 ∧
     W_table6ᴴ * pauli2 3 3 * W_table6 = pauli2 2 3) ∧
    -- Corrected Row 5 (`Uy1 * UFF`): measures `{r_yx, r_0x, r_y0}` (exact Table I right-hand column!):
    (W_fix5ᴴ * pauli2 0 3 * W_fix5 = pauli2 2 1 ∧
     W_fix5ᴴ * pauli2 3 0 * W_fix5 = pauli2 0 1 ∧
     W_fix5ᴴ * pauli2 3 3 * W_fix5 = pauli2 2 0) ∧
    -- Corrected Row 6 (`Uy2 * UFF`): measures `{r_x0, r_xy, r_0y}` (exact Table I right-hand column!):
    (W_fix6ᴴ * pauli2 0 3 * W_fix6 = pauli2 1 0 ∧
     W_fix6ᴴ * pauli2 3 0 * W_fix6 = pauli2 1 2 ∧
     W_fix6ᴴ * pauli2 3 3 * W_fix6 = pauli2 0 2) ∧
    -- Local MUB rotations (`Ux1 * Ux2`, `Uy1 * Uy2`) completing the optimal 5-setting MUB protocol:
    (W_Ux1Ux2ᴴ * pauli2 0 3 * W_Ux1Ux2 = -pauli2 0 2 ∧
     W_Ux1Ux2ᴴ * pauli2 3 0 * W_Ux1Ux2 = -pauli2 2 0 ∧
     W_Ux1Ux2ᴴ * pauli2 3 3 * W_Ux1Ux2 = pauli2 2 2) ∧
    (W_Uy1Uy2ᴴ * pauli2 0 3 * W_Uy1Uy2 = pauli2 0 1 ∧
     W_Uy1Uy2ᴴ * pauli2 3 0 * W_Uy1Uy2 = pauli2 1 0 ∧
     W_Uy1Uy2ᴴ * pauli2 3 3 * W_Uy1Uy2 = pauli2 1 1) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hstar2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  -- Prove the fundamental single-qubit & UFF conjugation laws first, then compose in 1 line each!
  have hUx : gateUxᴴ * pauliMat 1 * gateUx = pauliMat 1 ∧
      gateUxᴴ * pauliMat 2 * gateUx = pauliMat 3 ∧
      gateUxᴴ * pauliMat 3 * gateUx = -pauliMat 2 ∧
      gateUxᴴ * pauliMat 0 * gateUx = pauliMat 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [gateUx, expPauli, pauliMat, Real.cos_pi_div_four, Real.sin_pi_div_four,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hstar2] <;>
        grind [Complex.I_sq]
  have hUy : gateUyᴴ * pauliMat 1 * gateUy = -pauliMat 3 ∧
      gateUyᴴ * pauliMat 2 * gateUy = pauliMat 2 ∧
      gateUyᴴ * pauliMat 3 * gateUy = pauliMat 1 ∧
      gateUyᴴ * pauliMat 0 * gateUy = pauliMat 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [gateUy, expPauli, pauliMat, Real.cos_pi_div_four, Real.sin_pi_div_four,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hstar2] <;>
        grind [Complex.I_sq]
  have hUz : gateUzᴴ * pauliMat 1 * gateUz = pauliMat 2 ∧
      gateUzᴴ * pauliMat 2 * gateUz = -pauliMat 1 ∧
      gateUzᴴ * pauliMat 3 * gateUz = pauliMat 3 ∧
      gateUzᴴ * pauliMat 0 * gateUz = pauliMat 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [gateUz, expPauli, pauliMat, Real.cos_pi_div_four, Real.sin_pi_div_four,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hstar2] <;>
        grind [Complex.I_sq]
  have hkron_mul := kron2_mul
  have hkron_conj := kron2_conj
  have hkron_neg_l : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, kron2 (-A) B = -kron2 A B := fun A B => by
    ext i j; simp [kron2]
  have hkron_neg_r : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, kron2 A (-B) = -kron2 A B := fun A B => by
    ext i j; simp [kron2]
  have hI_conj : (pauliMat 0)ᴴ = pauliMat 0 := pauliMat_herm 0
  have hI_mul : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, pauliMat 0 * A = A ∧ A * pauliMat 0 = A := fun A => by
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two])
  -- Key `U_FF` Heisenberg actions on `{0z, z0, zz, 0x, x0, 0y, y0, xz, zx, yz, zy}`:
  have hUFF_conj :
      gateUFFᴴ * pauli2 0 3 * gateUFF = pauli2 2 1 ∧
      gateUFFᴴ * pauli2 3 0 * gateUFF = pauli2 1 2 ∧
      gateUFFᴴ * pauli2 3 3 * gateUFF = pauli2 3 3 ∧
      gateUFFᴴ * pauli2 0 1 * gateUFF = pauli2 1 0 ∧
      gateUFFᴴ * pauli2 1 0 * gateUFF = pauli2 0 1 ∧
      gateUFFᴴ * pauli2 0 2 * gateUFF = -pauli2 3 1 ∧
      gateUFFᴴ * pauli2 2 0 * gateUFF = -pauli2 1 3 ∧
      gateUFFᴴ * pauli2 1 3 * gateUFF = pauli2 2 0 ∧
      gateUFFᴴ * pauli2 3 1 * gateUFF = pauli2 0 2 ∧
      gateUFFᴴ * pauli2 2 3 * gateUFF = pauli2 3 2 ∧
      gateUFFᴴ * pauli2 3 2 * gateUFF = pauli2 2 3 :=
    ⟨uff_heisenberg_a.1, uff_heisenberg_a.2.1, uff_heisenberg_a.2.2,
     uff_heisenberg_b.1, uff_heisenberg_b.2.1, uff_heisenberg_b.2.2,
     uff_heisenberg_c.1, uff_heisenberg_c.2.1, uff_heisenberg_c.2.2,
     uff_heisenberg_d.1, uff_heisenberg_d.2⟩
  -- Helper for composing `((A * B)ᴴ * P * (A * B)) = Bᴴ * (Aᴴ * P * A) * B`:
  have hcomp : ∀ A B P : Matrix (Fin 4) (Fin 4) ℂ,
      (A * B)ᴴ * P * (A * B) = Bᴴ * (Aᴴ * P * A) * B := fun A B P => by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  -- Single-qubit lifted conjugation helpers:
  have hconj1 : ∀ (U P Q : Matrix (Fin 2) (Fin 2) ℂ),
      (kron2 U (pauliMat 0))ᴴ * kron2 P Q * kron2 U (pauliMat 0) = kron2 (Uᴴ * P * U) Q := fun U P Q => by
    rw [hkron_conj, hI_conj, hkron_mul, hkron_mul, (hI_mul Q).1, (hI_mul Q).2]
  have hconj2 : ∀ (U P Q : Matrix (Fin 2) (Fin 2) ℂ),
      (kron2 (pauliMat 0) U)ᴴ * kron2 P Q * kron2 (pauliMat 0) U = kron2 P (Uᴴ * Q * U) := fun U P Q => by
    rw [hkron_conj, hI_conj, hkron_mul, hkron_mul, (hI_mul P).1, (hI_mul P).2]
  -- Now every single row is a 2-line rewrite!
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  -- Row 2: `UFF * Ux1`
  · rw [hcomp, hUFF_conj.1]; dsimp only [gateUx1, pauli2]; rw [hconj1, hUx.2.1]
  · rw [hcomp, hUFF_conj.2.1]; dsimp only [gateUx1, pauli2]; rw [hconj1, hUx.1]
  · rw [hcomp, hUFF_conj.2.2.1]; dsimp only [gateUx1, pauli2]; rw [hconj1, hUx.2.2.1, hkron_neg_l]
  -- Row 3: `UFF * Uy1`
  · rw [hcomp, hUFF_conj.1]; dsimp only [gateUy1, pauli2]; rw [hconj1, hUy.2.1]
  · rw [hcomp, hUFF_conj.2.1]; dsimp only [gateUy1, pauli2]; rw [hconj1, hUy.1, hkron_neg_l]
  · rw [hcomp, hUFF_conj.2.2.1]; dsimp only [gateUy1, pauli2]; rw [hconj1, hUy.2.2.1]
  -- Row 4: `UFF * Uz1`
  · rw [hcomp, hUFF_conj.1]; dsimp only [gateUz1, pauli2]; rw [hconj1, hUz.2.1, hkron_neg_l]
  · rw [hcomp, hUFF_conj.2.1]; dsimp only [gateUz1, pauli2]; rw [hconj1, hUz.1]
  · rw [hcomp, hUFF_conj.2.2.1]; dsimp only [gateUz1, pauli2]; rw [hconj1, hUz.2.2.1]
  -- Row 5 (Table I as printed): `Uy1 * Uz1 * UFF`
  · rw [hcomp, hcomp]; dsimp only [gateUy1, gateUz1, pauli2]
    rw [hconj1, hUy.2.2.2, hconj1, hUz.2.2.2]; exact hUFF_conj.1
  · rw [hcomp, hcomp]; dsimp only [gateUy1, gateUz1, pauli2]
    rw [hconj1, hUy.2.2.1, hconj1, hUz.1]; exact hUFF_conj.2.2.2.2.2.2.1
  · rw [hcomp, hcomp]; dsimp only [gateUy1, gateUz1, pauli2]
    rw [hconj1, hUy.2.2.1, hconj1, hUz.1]; exact hUFF_conj.2.2.2.2.2.2.2.2.2.1
  -- Row 6 (Table I as printed): `Uy2 * Uz2 * UFF`
  · rw [hcomp, hcomp]; dsimp only [gateUy2, gateUz2, pauli2]
    rw [hconj2, hUy.2.2.1, hconj2, hUz.1]; exact hUFF_conj.2.2.2.2.2.1
  · rw [hcomp, hcomp]; dsimp only [gateUy2, gateUz2, pauli2]
    rw [hconj2, hUy.2.2.2, hconj2, hUz.2.2.2]; exact hUFF_conj.2.1
  · rw [hcomp, hcomp]; dsimp only [gateUy2, gateUz2, pauli2]
    rw [hconj2, hUy.2.2.1, hconj2, hUz.1]; exact hUFF_conj.2.2.2.2.2.2.2.2.2.2
  -- Corrected Row 5: `Uy1 * UFF`
  · rw [hcomp]; dsimp only [gateUy1, pauli2]; rw [hconj1, hUy.2.2.2]; exact hUFF_conj.1
  · rw [hcomp]; dsimp only [gateUy1, pauli2]; rw [hconj1, hUy.2.2.1]; exact hUFF_conj.2.2.2.2.1
  · rw [hcomp]; dsimp only [gateUy1, pauli2]; rw [hconj1, hUy.2.2.1]; exact hUFF_conj.2.2.2.2.2.2.2.1
  -- Corrected Row 6: `Uy2 * UFF`
  · rw [hcomp]; dsimp only [gateUy2, pauli2]; rw [hconj2, hUy.2.2.1]; exact hUFF_conj.2.2.2.1
  · rw [hcomp]; dsimp only [gateUy2, pauli2]; rw [hconj2, hUy.2.2.2]; exact hUFF_conj.2.1
  · rw [hcomp]; dsimp only [gateUy2, pauli2]; rw [hconj2, hUy.2.2.1]; exact hUFF_conj.2.2.2.2.2.2.2.2.1
  -- MUB local rotation `Ux1 * Ux2`:
  · rw [hcomp]; dsimp only [gateUx1, gateUx2, pauli2]
    rw [hconj1, hUx.2.2.2, hconj2, hUx.2.2.1, hkron_neg_r]
  · rw [hcomp]; dsimp only [gateUx1, gateUx2, pauli2]
    rw [hconj1, hUx.2.2.1, hkron_neg_l, Matrix.mul_neg, Matrix.neg_mul, hconj2, hUx.2.2.2]
  · rw [hcomp]; dsimp only [gateUx1, gateUx2, pauli2]
    rw [hconj1, hUx.2.2.1, hkron_neg_l, Matrix.mul_neg, Matrix.neg_mul, hconj2, hUx.2.2.1,
      hkron_neg_r, neg_neg]
  -- MUB local rotation `Uy1 * Uy2`:
  · rw [hcomp]; dsimp only [gateUy1, gateUy2, pauli2]
    rw [hconj1, hUy.2.2.2, hconj2, hUy.2.2.1]
  · rw [hcomp]; dsimp only [gateUy1, gateUy2, pauli2]
    rw [hconj1, hUy.2.2.1, hconj2, hUy.2.2.2]
  · rw [hcomp]; dsimp only [gateUy1, gateUy2, pauli2]
    rw [hconj1, hUy.2.2.1, hconj2, hUy.2.2.1]

/-- Helper: diagonal entries of `W ρ W†` are determined by `Tr((W† P W) ρ)` for `P ∈ {00, 0z, z0, zz}`. -/
private lemma diag_of_conj_from_heisenberg (W ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    let ρ' := W * ρ * Wᴴ
    (ρ' 0 0 + ρ' 1 1 + ρ' 2 2 + ρ' 3 3 = (Wᴴ * pauli2 0 0 * W * ρ).trace) ∧
    (ρ' 0 0 - ρ' 1 1 + ρ' 2 2 - ρ' 3 3 = (Wᴴ * pauli2 0 3 * W * ρ).trace) ∧
    (ρ' 0 0 + ρ' 1 1 - ρ' 2 2 - ρ' 3 3 = (Wᴴ * pauli2 3 0 * W * ρ).trace) ∧
    (ρ' 0 0 - ρ' 1 1 - ρ' 2 2 + ρ' 3 3 = (Wᴴ * pauli2 3 3 * W * ρ).trace) := by
  intro ρ'
  have hcyc : ∀ P : Matrix (Fin 4) (Fin 4) ℂ, (P * ρ').trace = (Wᴴ * P * W * ρ).trace := fun P => by
    dsimp only [ρ']
    calc (P * (W * ρ * Wᴴ)).trace = ((P * W * ρ) * Wᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Wᴴ * (P * W * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = (Wᴴ * P * W * ρ).trace := by simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hcyc]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli2, kron2, pauliMat,
      Fin.sum_univ_four]
  · rw [← hcyc]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli2, kron2, pauliMat,
      Fin.sum_univ_four]; ring
  · rw [← hcyc]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli2, kron2, pauliMat,
      Fin.sum_univ_four]; ring
  · rw [← hcyc]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli2, kron2, pauliMat,
      Fin.sum_univ_four]; ring

/-- Helper: unitarity of `gateUx1, gateUy1, gateUz1, gateUx2, gateUy2, gateUz2`. -/
private lemma single_lifted_unitary :
    gateUx1ᴴ * gateUx1 = 1 ∧ gateUy1ᴴ * gateUy1 = 1 ∧ gateUz1ᴴ * gateUz1 = 1 ∧
    gateUx2ᴴ * gateUx2 = 1 ∧ gateUy2ᴴ * gateUy2 = 1 ∧ gateUz2ᴴ * gateUz2 = 1 := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hstar2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  have h1 : gateUxᴴ * gateUx = 1 ∧ gateUyᴴ * gateUy = 1 ∧ gateUzᴴ * gateUz = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [gateUx, gateUy, gateUz, expPauli, pauliMat, Real.cos_pi_div_four,
          Real.sin_pi_div_four, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          hstar2] <;>
        grind [Complex.I_sq]
  have hkron_mul := kron2_mul
  have hkron_conj := kron2_conj
  have hI0 : (pauliMat 0)ᴴ * pauliMat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hkron11 : kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kron2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gateUx1]; rw [hkron_conj, hkron_mul, h1.1, hI0, hkron11]
  · dsimp only [gateUy1]; rw [hkron_conj, hkron_mul, h1.2.1, hI0, hkron11]
  · dsimp only [gateUz1]; rw [hkron_conj, hkron_mul, h1.2.2, hI0, hkron11]
  · dsimp only [gateUx2]; rw [hkron_conj, hkron_mul, hI0, h1.1, hkron11]
  · dsimp only [gateUy2]; rw [hkron_conj, hkron_mul, hI0, h1.2.1, hkron11]
  · dsimp only [gateUz2]; rw [hkron_conj, hkron_mul, hI0, h1.2.2, hkron11]

/-- **Eqs. (30)–(31) (p. 7 of arXiv:1009.4252v1)**:
Under `W = U_FF * U_{x1}`, the four diagonal elements of `ρ'_2 = W ρ_2 W†` satisfy exact Eq. (30)
and invert via exact Eq. (31) to `(r_{00}, r_{xy}, r_{yz}, r_{zx})`. -/
theorem eq30_eq31_UFF_Ux1_inversion (r : Fin 4 → Fin 4 → ℝ) :
    let W := gateUFF * gateUx1
    let ρ' := W * twoQubitBlochState r * Wᴴ
    (ρ' 0 0 = ((r 0 0 + r 1 2 - r 2 3 + r 3 1 : ℝ) : ℂ) / 4 ∧
     ρ' 1 1 = ((r 0 0 + r 1 2 + r 2 3 - r 3 1 : ℝ) : ℂ) / 4 ∧
     ρ' 2 2 = ((r 0 0 - r 1 2 + r 2 3 + r 3 1 : ℝ) : ℂ) / 4 ∧
     ρ' 3 3 = ((r 0 0 - r 1 2 - r 2 3 - r 3 1 : ℝ) : ℂ) / 4) ∧
    (ρ' 0 0 + ρ' 1 1 + ρ' 2 2 + ρ' 3 3 = (r 0 0 : ℂ) ∧
     ρ' 0 0 + ρ' 1 1 - ρ' 2 2 - ρ' 3 3 = (r 1 2 : ℂ) ∧
     -ρ' 0 0 + ρ' 1 1 + ρ' 2 2 - ρ' 3 3 = (r 2 3 : ℂ) ∧
     ρ' 0 0 - ρ' 1 1 + ρ' 2 2 - ρ' 3 3 = (r 3 1 : ℂ)) := by
  intro W ρ'
  have hdiag := diag_of_conj_from_heisenberg W (twoQubitBlochState r)
  have hacts := twoQubit_gate_heisenberg_actions.1
  have horth := (twoQubit_pauli_inversion_eq27 r).2.2.2.2
  have hW_unit : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gateUFFᴴ,
      gateUFF_explicit_and_unitary.2.2, Matrix.one_mul, single_lifted_unitary.1]
  have h00 : Wᴴ * pauli2 0 0 * W = pauli2 0 0 := by
    have hI : pauli2 0 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2, kron2, pauliMat]
    rw [hI, Matrix.mul_one, hW_unit]
  have hs0 : ρ' 0 0 + ρ' 1 1 + ρ' 2 2 + ρ' 3 3 = (r 0 0 : ℂ) := by
    rw [hdiag.1, h00, horth 0 0]
  have hs1 : ρ' 0 0 - ρ' 1 1 + ρ' 2 2 - ρ' 3 3 = (r 3 1 : ℂ) := by
    rw [hdiag.2.1, hacts.1, horth 3 1]
  have hs2 : ρ' 0 0 + ρ' 1 1 - ρ' 2 2 - ρ' 3 3 = (r 1 2 : ℂ) := by
    rw [hdiag.2.2.1, hacts.2.1, horth 1 2]
  have hs3 : ρ' 0 0 - ρ' 1 1 - ρ' 2 2 + ρ' 3 3 = -(r 2 3 : ℂ) := by
    rw [hdiag.2.2.2, hacts.2.2, Matrix.neg_mul, Matrix.trace_neg, horth 2 3]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hs0, hs2, by linear_combination -hs3, hs1⟩
  · push_cast; linear_combination (hs0 + hs1 + hs2 + hs3) / 4
  · push_cast; linear_combination (hs0 - hs1 + hs2 - hs3) / 4
  · push_cast; linear_combination (hs0 + hs1 - hs2 - hs3) / 4
  · push_cast; linear_combination (hs0 - hs1 - hs2 + hs3) / 4

/-- **Confirmed Erratum `e001` (Table I, p. 8 of arXiv:1009.4252v1 — Tomographic Incompleteness)**:
The six operations printed in Table I (`I`, `U_FF U_x1`, `U_FF U_y1`, `U_FF U_z1`,
`U_y1 U_z1 U_FF`, `U_y2 U_z2 U_FF`) are NOT tomographically complete: rows 5–6 duplicate the
observables of rows 3 and 2 rather than measuring `{r_0x, r_y0}` and `{r_x0, r_0y}`, leaving all
4 single-qubit local Bloch components `{r_0x, r_0y, r_x0, r_y0}` completely invisible.
Explicit counterexample: the maximally mixed state `ρ_A = I / 4` and the valid physical density
matrix `ρ_B = (I + (1/4)(σ_0⊗σ_x + σ_0⊗σ_y + σ_x⊗σ_0 + σ_y⊗σ_0)) / 4` (`ρ_A, ρ_B ≥ 0`,
`Tr ρ_A = Tr ρ_B = 1`, `ρ_A ≠ ρ_B`) produce IDENTICAL diagonal measurement probabilities
`(W ρ_A W†)_{k,k} = (W ρ_B W†)_{k,k} = 1/4` under ALL SIX Table I operations `W`. -/
theorem tableI_incomplete_erratum_e001 :
    let rA : Fin 4 → Fin 4 → ℝ := fun m n => if m = 0 ∧ n = 0 then 1 else 0
    let rB : Fin 4 → Fin 4 → ℝ := fun m n =>
      if m = 0 ∧ n = 0 then 1
      else if (m = 0 ∧ (n = 1 ∨ n = 2)) ∨ ((m = 1 ∨ m = 2) ∧ n = 0) then 1 / 4
      else 0
    let ρA := twoQubitBlochState rA
    let ρB := twoQubitBlochState rB
    let tableIOps : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ :=
      ![1, gateUFF * gateUx1, gateUFF * gateUy1, gateUFF * gateUz1,
        gateUy1 * gateUz1 * gateUFF, gateUy2 * gateUz2 * gateUFF]
    ρA.PosSemidef ∧ ρA.trace = 1 ∧
    ρB.PosSemidef ∧ ρB.trace = 1 ∧
    ρA ≠ ρB ∧
    ∀ (idx : Fin 6) (k : Fin 4),
      (tableIOps idx * ρA * (tableIOps idx)ᴴ) k k = (tableIOps idx * ρB * (tableIOps idx)ᴴ) k k := by
  intro rA rB ρA ρB tableIOps
  have hI0 : pauli2 0 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2, kron2, pauliMat]
  have hρA_eq : ρA = ((4 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    dsimp only [ρA, twoQubitBlochState, rA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli2, kron2, pauliMat, Fin.sum_univ_four, Complex.real_smul]
  have hρA_psd : ρA.PosSemidef := by
    rw [hρA_eq]; exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
  have hρA_tr : ρA.trace = 1 := by
    rw [hρA_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [Complex.real_smul]; push_cast; norm_num
  have hρB_psd : ρB.PosSemidef := by
    have hPauli_psd : ∀ m n : Fin 4, (pauli2 0 0 + pauli2 m n).PosSemidef := by
      intro m n
      let M : Matrix (Fin 4) (Fin 4) ℂ := pauli2 0 0 + pauli2 m n
      have hMh : Mᴴ = M := by
        dsimp only [M, pauli2]
        rw [Matrix.conjTranspose_add, kron2_conj, kron2_conj, pauliMat_herm, pauliMat_herm, pauliMat_herm]
      have hM2 : M * M = (2 : ℝ) • M := by
        dsimp only [M]
        rw [hI0, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul]
        have hp2 : pauli2 m n * pauli2 m n = 1 := by
          rw [pauli2, kron2_mul, pauliMat_sq, pauliMat_sq]; exact hI0
        rw [hp2]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
      have hM_eq : M = ((2 : ℝ)⁻¹ : ℝ) • (Mᴴ * M) := by
        rw [hMh, hM2, smul_smul]; norm_num
      rw [show pauli2 0 0 + pauli2 m n = M from rfl, hM_eq]
      exact (Matrix.posSemidef_conjTranspose_mul_self M).smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    have hdecomp : ρB = ((16 : ℝ)⁻¹ : ℝ) •
        ((pauli2 0 0 + pauli2 0 1) + (pauli2 0 0 + pauli2 0 2) +
         (pauli2 0 0 + pauli2 1 0) + (pauli2 0 0 + pauli2 2 0)) := by
      have hsumB : ρB = ((4 : ℂ)⁻¹) • (pauli2 0 0 + ((1 / 4 : ℝ) : ℂ) • pauli2 0 1 +
          ((1 / 4 : ℝ) : ℂ) • pauli2 0 2 + ((1 / 4 : ℝ) : ℂ) • pauli2 1 0 +
          ((1 / 4 : ℝ) : ℂ) • pauli2 2 0) := by
        dsimp only [ρB, twoQubitBlochState]
        simp only [Fin.sum_univ_four, rB]
        norm_num
      rw [hsumB]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
      push_cast; ring
    rw [hdecomp]
    exact ((((hPauli_psd 0 1).add (hPauli_psd 0 2)).add (hPauli_psd 1 0)).add (hPauli_psd 2 0)).smul
      (by norm_num : (0 : ℝ) ≤ (16 : ℝ)⁻¹)
  have hρB_tr : ρB.trace = 1 := by
    have h := (twoQubit_pauli_inversion_eq27 rB).1
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
    simpa [ρB, rB] using h
  have hne : ρA ≠ ρB := by
    intro hEq
    have h01 := congrFun (congrFun hEq 0) 1
    simp [ρA, ρB, twoQubitBlochState, rA, rB, pauli2, kron2, pauliMat, Fin.sum_univ_four] at h01
    have hre := congrArg Complex.re h01
    norm_num at hre
  refine ⟨hρA_psd, hρA_tr, hρB_psd, hρB_tr, hne, ?_⟩
  -- For every `idx : Fin 6`, all 4 Walsh–Hadamard sums of `W ρA W†` and `W ρB W†` agree (`1, 0, 0, 0`),
  -- hence all 4 diagonal entries agree (`= 1/4`)!
  have hacts := twoQubit_gate_heisenberg_actions
  have horthA := (twoQubit_pauli_inversion_eq27 rA).2.2.2.2
  have horthB := (twoQubit_pauli_inversion_eq27 rB).2.2.2.2
  have hunit_table : ∀ idx : Fin 6, (tableIOps idx)ᴴ * tableIOps idx = 1 := by
    intro idx
    have hUFF := gateUFF_explicit_and_unitary.2.2
    have h1 := single_lifted_unitary
    fin_cases idx
    · show (1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * 1 = 1; simp
    · show (gateUFF * gateUx1)ᴴ * (gateUFF * gateUx1) = 1
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gateUFFᴴ, hUFF, Matrix.one_mul, h1.1]
    · show (gateUFF * gateUy1)ᴴ * (gateUFF * gateUy1) = 1
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gateUFFᴴ, hUFF, Matrix.one_mul, h1.2.1]
    · show (gateUFF * gateUz1)ᴴ * (gateUFF * gateUz1) = 1
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gateUFFᴴ, hUFF, Matrix.one_mul, h1.2.2.1]
    · show (gateUy1 * gateUz1 * gateUFF)ᴴ * (gateUy1 * gateUz1 * gateUFF) = 1
      calc (gateUy1 * gateUz1 * gateUFF)ᴴ * (gateUy1 * gateUz1 * gateUFF)
          = gateUFFᴴ * (gateUz1ᴴ * ((gateUy1ᴴ * gateUy1) * gateUz1) * gateUFF) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = gateUFFᴴ * ((gateUz1ᴴ * gateUz1) * gateUFF) := by
            rw [h1.2.1, Matrix.one_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h1.2.2.1, Matrix.one_mul, hUFF]
    · show (gateUy2 * gateUz2 * gateUFF)ᴴ * (gateUy2 * gateUz2 * gateUFF) = 1
      calc (gateUy2 * gateUz2 * gateUFF)ᴴ * (gateUy2 * gateUz2 * gateUFF)
          = gateUFFᴴ * (gateUz2ᴴ * ((gateUy2ᴴ * gateUy2) * gateUz2) * gateUFF) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = gateUFFᴴ * ((gateUz2ᴴ * gateUz2) * gateUFF) := by
            rw [h1.2.2.2.2.1, Matrix.one_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h1.2.2.2.2.2, Matrix.one_mul, hUFF]
  have heq_of_wh : ∀ (M N : Matrix (Fin 4) (Fin 4) ℂ),
      M 0 0 + M 1 1 + M 2 2 + M 3 3 = N 0 0 + N 1 1 + N 2 2 + N 3 3 →
      M 0 0 - M 1 1 + M 2 2 - M 3 3 = N 0 0 - N 1 1 + N 2 2 - N 3 3 →
      M 0 0 + M 1 1 - M 2 2 - M 3 3 = N 0 0 + N 1 1 - N 2 2 - N 3 3 →
      M 0 0 - M 1 1 - M 2 2 + M 3 3 = N 0 0 - N 1 1 - N 2 2 + N 3 3 →
      ∀ k : Fin 4, M k k = N k k := by
    intro M N h0 h1 h2 h3 k
    fin_cases k
    · show M 0 0 = N 0 0; linear_combination (h0 + h1 + h2 + h3) / 4
    · show M 1 1 = N 1 1; linear_combination (h0 - h1 + h2 - h3) / 4
    · show M 2 2 = N 2 2; linear_combination (h0 + h1 - h2 - h3) / 4
    · show M 3 3 = N 3 3; linear_combination (h0 - h1 - h2 + h3) / 4
  intro idx k
  refine heq_of_wh _ _ ?_ ?_ ?_ ?_ k
  · have hW := hunit_table idx
    rw [(diag_of_conj_from_heisenberg _ _).1, (diag_of_conj_from_heisenberg _ _).1,
      hI0, Matrix.mul_one, hW, ← hI0, horthA 0 0, horthB 0 0]
    simp [rA, rB]
  · rw [(diag_of_conj_from_heisenberg _ _).2.1, (diag_of_conj_from_heisenberg _ _).2.1]
    fin_cases idx
    · show ((1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * pauli2 0 3 * 1 * ρA).trace =
          ((1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * pauli2 0 3 * 1 * ρB).trace
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ρA, ρB, horthA, horthB]
      simp [rA, rB]
    · show ((gateUFF * gateUx1)ᴴ * pauli2 0 3 * (gateUFF * gateUx1) * ρA).trace =
          ((gateUFF * gateUx1)ᴴ * pauli2 0 3 * (gateUFF * gateUx1) * ρB).trace
      rw [hacts.1.1, horthA, horthB]; simp [rA, rB]
    · show ((gateUFF * gateUy1)ᴴ * pauli2 0 3 * (gateUFF * gateUy1) * ρA).trace =
          ((gateUFF * gateUy1)ᴴ * pauli2 0 3 * (gateUFF * gateUy1) * ρB).trace
      rw [hacts.2.1.1, horthA, horthB]; simp [rA, rB]
    · show ((gateUFF * gateUz1)ᴴ * pauli2 0 3 * (gateUFF * gateUz1) * ρA).trace =
          ((gateUFF * gateUz1)ᴴ * pauli2 0 3 * (gateUFF * gateUz1) * ρB).trace
      rw [hacts.2.2.1.1, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg,
        horthA, horthB]; simp [rA, rB]
    · show ((gateUy1 * gateUz1 * gateUFF)ᴴ * pauli2 0 3 * (gateUy1 * gateUz1 * gateUFF) * ρA).trace =
          ((gateUy1 * gateUz1 * gateUFF)ᴴ * pauli2 0 3 * (gateUy1 * gateUz1 * gateUFF) * ρB).trace
      rw [hacts.2.2.2.1.1, horthA, horthB]; simp [rA, rB]
    · show ((gateUy2 * gateUz2 * gateUFF)ᴴ * pauli2 0 3 * (gateUy2 * gateUz2 * gateUFF) * ρA).trace =
          ((gateUy2 * gateUz2 * gateUFF)ᴴ * pauli2 0 3 * (gateUy2 * gateUz2 * gateUFF) * ρB).trace
      rw [hacts.2.2.2.2.1.1, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg,
        horthA, horthB]; simp [rA, rB]
  · rw [(diag_of_conj_from_heisenberg _ _).2.2.1, (diag_of_conj_from_heisenberg _ _).2.2.1]
    fin_cases idx
    · show ((1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * pauli2 3 0 * 1 * ρA).trace =
          ((1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * pauli2 3 0 * 1 * ρB).trace
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ρA, ρB, horthA, horthB]
      simp [rA, rB]
    · show ((gateUFF * gateUx1)ᴴ * pauli2 3 0 * (gateUFF * gateUx1) * ρA).trace =
          ((gateUFF * gateUx1)ᴴ * pauli2 3 0 * (gateUFF * gateUx1) * ρB).trace
      rw [hacts.1.2.1, horthA, horthB]; simp [rA, rB]
    · show ((gateUFF * gateUy1)ᴴ * pauli2 3 0 * (gateUFF * gateUy1) * ρA).trace =
          ((gateUFF * gateUy1)ᴴ * pauli2 3 0 * (gateUFF * gateUy1) * ρB).trace
      rw [hacts.2.1.2.1, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg,
        horthA, horthB]; simp [rA, rB]
    · show ((gateUFF * gateUz1)ᴴ * pauli2 3 0 * (gateUFF * gateUz1) * ρA).trace =
          ((gateUFF * gateUz1)ᴴ * pauli2 3 0 * (gateUFF * gateUz1) * ρB).trace
      rw [hacts.2.2.1.2.1, horthA, horthB]; simp [rA, rB]
    · show ((gateUy1 * gateUz1 * gateUFF)ᴴ * pauli2 3 0 * (gateUy1 * gateUz1 * gateUFF) * ρA).trace =
          ((gateUy1 * gateUz1 * gateUFF)ᴴ * pauli2 3 0 * (gateUy1 * gateUz1 * gateUFF) * ρB).trace
      rw [hacts.2.2.2.1.2.1, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg,
        horthA, horthB]; simp [rA, rB]
    · show ((gateUy2 * gateUz2 * gateUFF)ᴴ * pauli2 3 0 * (gateUy2 * gateUz2 * gateUFF) * ρA).trace =
          ((gateUy2 * gateUz2 * gateUFF)ᴴ * pauli2 3 0 * (gateUy2 * gateUz2 * gateUFF) * ρB).trace
      rw [hacts.2.2.2.2.1.2.1, horthA, horthB]; simp [rA, rB]
  · rw [(diag_of_conj_from_heisenberg _ _).2.2.2, (diag_of_conj_from_heisenberg _ _).2.2.2]
    fin_cases idx
    · show ((1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * pauli2 3 3 * 1 * ρA).trace =
          ((1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * pauli2 3 3 * 1 * ρB).trace
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ρA, ρB, horthA, horthB]
      simp [rA, rB]
    · show ((gateUFF * gateUx1)ᴴ * pauli2 3 3 * (gateUFF * gateUx1) * ρA).trace =
          ((gateUFF * gateUx1)ᴴ * pauli2 3 3 * (gateUFF * gateUx1) * ρB).trace
      rw [hacts.1.2.2, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg,
        horthA, horthB]; simp [rA, rB]
    · show ((gateUFF * gateUy1)ᴴ * pauli2 3 3 * (gateUFF * gateUy1) * ρA).trace =
          ((gateUFF * gateUy1)ᴴ * pauli2 3 3 * (gateUFF * gateUy1) * ρB).trace
      rw [hacts.2.1.2.2, horthA, horthB]; simp [rA, rB]
    · show ((gateUFF * gateUz1)ᴴ * pauli2 3 3 * (gateUFF * gateUz1) * ρA).trace =
          ((gateUFF * gateUz1)ᴴ * pauli2 3 3 * (gateUFF * gateUz1) * ρB).trace
      rw [hacts.2.2.1.2.2, horthA, horthB]; simp [rA, rB]
    · show ((gateUy1 * gateUz1 * gateUFF)ᴴ * pauli2 3 3 * (gateUy1 * gateUz1 * gateUFF) * ρA).trace =
          ((gateUy1 * gateUz1 * gateUFF)ᴴ * pauli2 3 3 * (gateUy1 * gateUz1 * gateUFF) * ρB).trace
      rw [hacts.2.2.2.1.2.2, horthA, horthB]; simp [rA, rB]
    · show ((gateUy2 * gateUz2 * gateUFF)ᴴ * pauli2 3 3 * (gateUy2 * gateUz2 * gateUFF) * ρA).trace =
          ((gateUy2 * gateUz2 * gateUFF)ᴴ * pauli2 3 3 * (gateUy2 * gateUz2 * gateUFF) * ρB).trace
      rw [hacts.2.2.2.2.1.2.2, horthA, horthB]; simp [rA, rB]

/-- **Corrected 6-Setting Protocol & Optimal 5-Setting MUB Protocol (Sec. IV.B & Table I fix)**:
1. Replacing Table I rows 5–6 (`U_y1 U_z1 U_FF`, `U_y2 U_z2 U_FF`) by `U_y1 U_FF` and `U_y2 U_FF`
   achieves complete 15-parameter two-qubit tomography matching Table I's target column: any two
   two-qubit Bloch states with identical diagonal probabilities across the 6 corrected settings
   are equal (`r₁ = r₂`);
2. Moreover, the **optimal 5-setting MUB protocol**
   `{I, U_x1 U_x2, U_y1 U_y2, U_FF U_x1, U_FF U_y1}` (`5 = 2^2 + 1` QND settings!)
   recovers all 15 non-identity Pauli parameters with zero redundancy (`5 × 3 = 15`), so any two
   two-qubit Bloch states with identical diagonal probabilities across these 5 settings are equal. -/
theorem corrected_six_setting_and_optimal_five_setting_mub :
    let fixed6 : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ :=
      ![1, gateUFF * gateUx1, gateUFF * gateUy1, gateUFF * gateUz1,
        gateUy1 * gateUFF, gateUy2 * gateUFF]
    let mub5 : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ :=
      ![1, gateUx1 * gateUx2, gateUy1 * gateUy2, gateUFF * gateUx1, gateUFF * gateUy1]
    (∀ r₁ r₂ : Fin 4 → Fin 4 → ℝ,
      (∀ (idx : Fin 6) (k : Fin 4),
        (fixed6 idx * twoQubitBlochState r₁ * (fixed6 idx)ᴴ) k k =
        (fixed6 idx * twoQubitBlochState r₂ * (fixed6 idx)ᴴ) k k) →
      r₁ = r₂) ∧
    (∀ r₁ r₂ : Fin 4 → Fin 4 → ℝ,
      (∀ (idx : Fin 5) (k : Fin 4),
        (mub5 idx * twoQubitBlochState r₁ * (mub5 idx)ᴴ) k k =
        (mub5 idx * twoQubitBlochState r₂ * (mub5 idx)ᴴ) k k) →
      r₁ = r₂) := by
  intro fixed6 mub5
  have hacts := twoQubit_gate_heisenberg_actions
  have hI0 : pauli2 0 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2, kron2, pauliMat]
  have hreal : ∀ {a b : ℝ}, (a : ℂ) = (b : ℂ) → a = b := fun h => Complex.ofReal_injective h
  have hneg : ∀ {a b : ℝ}, -(a : ℂ) = -(b : ℂ) → a = b := fun h => Complex.ofReal_injective (neg_inj.mp h)
  -- Helper extracting equality of `Tr((W† P W) ρ1) = Tr((W† P W) ρ2)` from identical diagonal of `W ρ W†`:
  have hwh_eq : ∀ (W : Matrix (Fin 4) (Fin 4) ℂ) (r₁ r₂ : Fin 4 → Fin 4 → ℝ),
      (∀ k : Fin 4, (W * twoQubitBlochState r₁ * Wᴴ) k k = (W * twoQubitBlochState r₂ * Wᴴ) k k) →
      (Wᴴ * pauli2 0 0 * W * twoQubitBlochState r₁).trace = (Wᴴ * pauli2 0 0 * W * twoQubitBlochState r₂).trace ∧
      (Wᴴ * pauli2 0 3 * W * twoQubitBlochState r₁).trace = (Wᴴ * pauli2 0 3 * W * twoQubitBlochState r₂).trace ∧
      (Wᴴ * pauli2 3 0 * W * twoQubitBlochState r₁).trace = (Wᴴ * pauli2 3 0 * W * twoQubitBlochState r₂).trace ∧
      (Wᴴ * pauli2 3 3 * W * twoQubitBlochState r₁).trace = (Wᴴ * pauli2 3 3 * W * twoQubitBlochState r₂).trace := by
    intro W r₁ r₂ hdiag
    have d1 := diag_of_conj_from_heisenberg W (twoQubitBlochState r₁)
    have d2 := diag_of_conj_from_heisenberg W (twoQubitBlochState r₂)
    refine ⟨by rw [← d1.1, ← d2.1, hdiag 0, hdiag 1, hdiag 2, hdiag 3],
            by rw [← d1.2.1, ← d2.2.1, hdiag 0, hdiag 1, hdiag 2, hdiag 3],
            by rw [← d1.2.2.1, ← d2.2.2.1, hdiag 0, hdiag 1, hdiag 2, hdiag 3],
            by rw [← d1.2.2.2, ← d2.2.2.2, hdiag 0, hdiag 1, hdiag 2, hdiag 3]⟩
  constructor
  · -- Part 1: Corrected 6-setting completeness:
    intro r₁ r₂ hEq
    have o1 := (twoQubit_pauli_inversion_eq27 r₁).2.2.2.2
    have o2 := (twoQubit_pauli_inversion_eq27 r₂).2.2.2.2
    have s0 := hwh_eq (fixed6 0) r₁ r₂ (hEq 0)
    have s1 := hwh_eq (fixed6 1) r₁ r₂ (hEq 1)
    have s2 := hwh_eq (fixed6 2) r₁ r₂ (hEq 2)
    have s3 := hwh_eq (fixed6 3) r₁ r₂ (hEq 3)
    have s4 := hwh_eq (fixed6 4) r₁ r₂ (hEq 4)
    have s5 := hwh_eq (fixed6 5) r₁ r₂ (hEq 5)
    dsimp only [fixed6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at s0 s1 s2 s3 s4 s5
    funext m n
    fin_cases m <;> fin_cases n
    · have h := s0.1; simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, o1, o2] at h; exact hreal h
    · have h := s4.2.2.1; rw [hacts.2.2.2.2.2.1.2.1, o1, o2] at h; exact hreal h
    · have h := s5.2.2.2; rw [hacts.2.2.2.2.2.2.1.2.2, o1, o2] at h; exact hreal h
    · have h := s0.2.1; simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, o1, o2] at h; exact hreal h
    · have h := s5.2.1; rw [hacts.2.2.2.2.2.2.1.1, o1, o2] at h; exact hreal h
    · have h := s3.2.1; rw [hacts.2.2.1.1, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg, o1, o2] at h; exact hneg h
    · have h := s1.2.2.1; rw [hacts.1.2.1, o1, o2] at h; exact hreal h
    · have h := s2.2.2.2; rw [hacts.2.1.2.2, o1, o2] at h; exact hreal h
    · have h := s4.2.2.2; rw [hacts.2.2.2.2.2.1.2.2, o1, o2] at h; exact hreal h
    · have h := s2.2.1; rw [hacts.2.1.1, o1, o2] at h; exact hreal h
    · have h := s3.2.2.1; rw [hacts.2.2.1.2.1, o1, o2] at h; exact hreal h
    · have h := s1.2.2.2; rw [hacts.1.2.2, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg, o1, o2] at h; exact hneg h
    · have h := s0.2.2.1; simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, o1, o2] at h; exact hreal h
    · have h := s1.2.1; rw [hacts.1.1, o1, o2] at h; exact hreal h
    · have h := s2.2.2.1; rw [hacts.2.1.2.1, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg, o1, o2] at h; exact hneg h
    · have h := s0.2.2.2; simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, o1, o2] at h; exact hreal h
  · -- Part 2: Optimal 5-setting MUB completeness:
    intro r₁ r₂ hEq
    have o1 := (twoQubit_pauli_inversion_eq27 r₁).2.2.2.2
    have o2 := (twoQubit_pauli_inversion_eq27 r₂).2.2.2.2
    have s0 := hwh_eq (mub5 0) r₁ r₂ (hEq 0)
    have s1 := hwh_eq (mub5 1) r₁ r₂ (hEq 1)
    have s2 := hwh_eq (mub5 2) r₁ r₂ (hEq 2)
    have s3 := hwh_eq (mub5 3) r₁ r₂ (hEq 3)
    have s4 := hwh_eq (mub5 4) r₁ r₂ (hEq 4)
    dsimp only [mub5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at s0 s1 s2 s3 s4
    funext m n
    fin_cases m <;> fin_cases n
    · have h := s0.1; simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, o1, o2] at h; exact hreal h
    · have h := s2.2.1; rw [hacts.2.2.2.2.2.2.2.2.1, o1, o2] at h; exact hreal h
    · have h := s1.2.1; rw [hacts.2.2.2.2.2.2.2.1.1, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg, o1, o2] at h; exact hneg h
    · have h := s0.2.1; simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, o1, o2] at h; exact hreal h
    · have h := s2.2.2.1; rw [hacts.2.2.2.2.2.2.2.2.2.1, o1, o2] at h; exact hreal h
    · have h := s2.2.2.2; rw [hacts.2.2.2.2.2.2.2.2.2.2, o1, o2] at h; exact hreal h
    · have h := s3.2.2.1; rw [hacts.1.2.1, o1, o2] at h; exact hreal h
    · have h := s4.2.2.2; rw [hacts.2.1.2.2, o1, o2] at h; exact hreal h
    · have h := s1.2.2.1; rw [hacts.2.2.2.2.2.2.2.1.2.1, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg, o1, o2] at h; exact hneg h
    · have h := s4.2.1; rw [hacts.2.1.1, o1, o2] at h; exact hreal h
    · have h := s1.2.2.2; rw [hacts.2.2.2.2.2.2.2.1.2.2, o1, o2] at h; exact hreal h
    · have h := s3.2.2.2; rw [hacts.1.2.2, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg, o1, o2] at h; exact hneg h
    · have h := s0.2.2.1; simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, o1, o2] at h; exact hreal h
    · have h := s3.2.1; rw [hacts.1.1, o1, o2] at h; exact hreal h
    · have h := s4.2.2.1; rw [hacts.2.1.2.1, Matrix.neg_mul, Matrix.trace_neg, Matrix.neg_mul, Matrix.trace_neg, o1, o2] at h; exact hneg h
    · have h := s0.2.2.2; simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, o1, o2] at h; exact hreal h

/-! ## Section 4: Worked Two-Qubit Example Audit (`Eqs. 32–33`, `Erratum e002`) & `N`-Qubit Resources -/

/-- Exact Pauli table `r_{mn}` printed in Eq. (32) (p. 7 of arXiv:1009.4252v1). -/
noncomputable def eq32BlochCoeffs : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 1
  | 0, 3 => -(1 / 5)
  | 1, 1 => 1 / 4
  | 1, 3 => 3 / 5
  | 2, 2 => -(1 / 4)
  | 3, 0 => -(2 / 5)
  | 3, 1 => 1 / 8
  | _, _ => 0

/-- Matrix printed in Eq. (33) (p. 8 of arXiv:1009.4252v1). -/
noncomputable def eq33PrintedMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(1 / 10 : ℂ), (313 / 10000 : ℂ) - (313 / 10000 : ℂ) * Complex.I,
     (3 / 20 : ℂ) - (3 / 20 : ℂ) * Complex.I, -(1 / 8 : ℂ) * Complex.I;
     (313 / 10000 : ℂ) + (313 / 10000 : ℂ) * Complex.I, (2 / 10 : ℂ),
     (1 / 8 : ℂ), -(3 / 20 : ℂ) + (3 / 20 : ℂ) * Complex.I;
     (3 / 20 : ℂ) + (3 / 20 : ℂ) * Complex.I, (1 / 8 : ℂ),
     (3 / 10 : ℂ), -(313 / 10000 : ℂ) + (313 / 10000 : ℂ) * Complex.I;
     (1 / 8 : ℂ) * Complex.I, -(3 / 20 : ℂ) - (3 / 20 : ℂ) * Complex.I,
     -(313 / 10000 : ℂ) + (313 / 10000 : ℂ) * Complex.I, (4 / 10 : ℂ)]

/-- **Confirmed Erratum `e002` (`Eq. 32` vs `Eq. 33`, pp. 7–8 of arXiv:1009.4252v1)**:
1. The exact `4 × 4` density matrix defined by the Pauli coefficients in Eq. (32) is purely real-symmetric:
   `ρ_11 = 1/10, ρ_22 = 2/10, ρ_33 = 3/10, ρ_44 = 4/10, ρ_12 = 1/32, ρ_13 = 3/20, ρ_14 = 1/8, ρ_23 = 0, ρ_24 = -3/20, ρ_34 = -1/32`;
2. It contradicts the matrix printed in Eq. (33) on all off-diagonal entries (`ρ_14 = 1/8 ≠ -i/8`, `ρ_23 = 0 ≠ 1/8`, etc.);
3. Furthermore, the printed matrix in Eq. (33) is NOT even Hermitian because `(eq33) 2 3 = (eq33) 3 2 = -0.0313 + 0.0313 i` has nonzero imaginary part with the same sign on both sides of the diagonal. -/
theorem eq32_vs_eq33_erratum_e002 :
    let ρ32 := twoQubitBlochState eq32BlochCoeffs
    ρ32 = !![(1 / 10 : ℂ), (1 / 32 : ℂ), (3 / 20 : ℂ), (1 / 8 : ℂ);
             (1 / 32 : ℂ), (2 / 10 : ℂ), 0, -(3 / 20 : ℂ);
             (3 / 20 : ℂ), 0, (3 / 10 : ℂ), -(1 / 32 : ℂ);
             (1 / 8 : ℂ), -(3 / 20 : ℂ), -(1 / 32 : ℂ), (4 / 10 : ℂ)] ∧
    ρ32 ≠ eq33PrintedMatrix ∧
    ¬ eq33PrintedMatrix.IsHermitian := by
  intro ρ32
  have hsum32 : ρ32 = ((4 : ℂ)⁻¹) • (pauli2 0 0 + ((-(1 / 5 : ℝ) : ℝ) : ℂ) • pauli2 0 3 +
      ((1 / 4 : ℝ) : ℂ) • pauli2 1 1 + ((3 / 5 : ℝ) : ℂ) • pauli2 1 3 +
      ((-(1 / 4 : ℝ) : ℝ) : ℂ) • pauli2 2 2 + ((-(2 / 5 : ℝ) : ℝ) : ℂ) • pauli2 3 0 +
      ((1 / 8 : ℝ) : ℂ) • pauli2 3 1) := by
    dsimp only [ρ32, twoQubitBlochState]
    congr 1
    simp only [Fin.sum_univ_four, eq32BlochCoeffs, Complex.ofReal_zero, zero_smul, add_zero,
      zero_add, Complex.ofReal_one, one_smul]
    abel
  have hexact : ρ32 = !![(1 / 10 : ℂ), (1 / 32 : ℂ), (3 / 20 : ℂ), (1 / 8 : ℂ);
                         (1 / 32 : ℂ), (2 / 10 : ℂ), 0, -(3 / 20 : ℂ);
                         (3 / 20 : ℂ), 0, (3 / 10 : ℂ), -(1 / 32 : ℂ);
                         (1 / 8 : ℂ), -(3 / 20 : ℂ), -(1 / 32 : ℂ), (4 / 10 : ℂ)] := by
    rw [hsum32]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli2, kron2, pauliMat] <;> grind [Complex.I_sq]
  refine ⟨hexact, ?_, ?_⟩
  · intro hEq
    have h12 := congrFun (congrFun hEq 1) 2
    rw [hexact] at h12
    simp [eq33PrintedMatrix] at h12
  · intro hHerm
    have h23 := congrFun (congrFun hHerm.eq 2) 3
    have him := congrArg Complex.im h23
    norm_num [Matrix.conjTranspose_apply, eq33PrintedMatrix] at him

/-- **`N`-Qubit QND Resource Advantage (Sec. IV–V, pp. 7–8)**:
For `N` qubits (`d = 2^N`):
1. Each QND measurement kind simultaneously determines all `2^N - 1` diagonal parameters, so
   `2^N + 1` MUB QND settings cover all `4^N - 1 = (2^N - 1)(2^N + 1)` real density-matrix parameters;
2. For all `N ≥ 2`, the QND setting count `2^N + 1` is strictly smaller than the destructively
   projective (DP) count `4^N - 1`, saving `(2^N - 2) * (2^N + 1)` measurement settings;
3. For `N = 2`, the optimal 5-setting MUB saves 10 settings (`15 - 5 = 10`) and the corrected
   6-setting FLICFORQ protocol saves 9 settings (`15 - 6 = 9`). -/
theorem nQubit_qnd_resource_advantage (N : ℕ) (hN : 2 ≤ N) :
    (2 ^ N - 1) * (2 ^ N + 1) = 4 ^ N - 1 ∧
    2 ^ N + 1 < 4 ^ N - 1 ∧
    (4 ^ N - 1) - (2 ^ N + 1) = (2 ^ N - 2) * (2 ^ N + 1) := by
  have h2ge4 : 4 ≤ 2 ^ N := by
    have : 2 ^ 2 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    omega
  have h4eq : 4 ^ N = 2 ^ N * 2 ^ N := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, Nat.mul_pow]
  have h4ge16 : 16 ≤ 4 ^ N := by rw [h4eq]; nlinarith
  have hlt : 2 ^ N + 2 < 4 ^ N := by rw [h4eq]; nlinarith
  refine ⟨?_, by omega, ?_⟩
  · zify [show 1 ≤ 2 ^ N by omega, show 1 ≤ 4 ^ N by omega]
    have h4z : (4 : ℤ) ^ N = (2 : ℤ) ^ N * (2 : ℤ) ^ N := by
      rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]
    rw [h4z]; ring
  · have hadd : (2 ^ N - 2) * (2 ^ N + 1) + (2 ^ N + 1) + 1 = 4 ^ N := by
      zify [show 2 ≤ 2 ^ N by omega]
      have h4z : (4 : ℤ) ^ N = (2 : ℤ) ^ N * (2 : ℤ) ^ N := by
        rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]
      rw [h4z]; ring
    omega

end QatlibQuantumMeasurement.Papers.HighEffQST10
