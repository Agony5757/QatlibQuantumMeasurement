module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.CramerMPS10.LocalWitness

@[expose] public section

open scoped ComplexOrder Matrix Kronecker BigOperators

/-!
# Efficient Quantum State Tomography: Sequential Disentangling, Knabe-Type Local Gap
# Bounds, Cluster & GHZ Benchmarks, and Confirmed Errata

Extends the `CramerMPS10` formalization of Marcus Cramer, Martin B. Plenio,
Steven T. Flammia, David Gross, Stephen D. Bartlett, Rolando Somma,
Olivier Landon-Cardinal, Yi-Kai Liu, and David Poulin,
*Efficient quantum state tomography*, arXiv:1101.4366v1 (Nat. Commun. 1, 149 (2010)),
preserving the existing `EnergyCertificate`, `FidelityWitness`, and `LocalWitness`
modules untouched:

* **Part 1 — Scheme A Sequential Disentangling & Linear Error Accumulation
  (Sec. II.A, Methods IV.A, Eqs. 1, 11–16)**:
  - Explicit unitary construction `disentangleUnitary` (Eq. 1) proving unitarity and exact
    single-site disentanglement for any state whose first-`κ` reduction is supported on
    an `R ≤ d^{κ-1}`-dimensional orthonormal frame;
  - Exact normalized multi-step error recursion (`1 + ‖e_{i+1}^{cm}‖² = (1 + ‖r_{i+1}‖²)(1 + ‖e_i^{cm}‖²)`);
  - **Confirmed erratum `e001`** (Methods IV.A, Eqs. 11–16, p. 7): refuting both the
    printed subadditivity `ε_{i+1}^{cm} ≤ ε_i^{cm} + ε_{i+1}` for the squared-norm error
    `ε_i = ⟨e_i|e_i⟩` (explicit counterexample `ε_1 = ε_2 = 1 ⟹ ε_2^{cm} = 3 > 2`) and the
    unnormalized identity `‖|φ⟩ - |ψ⟩‖ = ‖|e^{cm}⟩‖` in Eq. (16);
  - Two repaired linear error-accumulation bounds: exact product fidelity
    `F = ∏ (1 - δ_i) ≥ 1 - ∑ δ_i ≥ 1 - N δ_max` (in terms of post-selection failure
    probabilities `δ_i = ‖r_i‖² / (1 + ‖r_i‖²)`) and exact Euclidean/triangle-inequality
    error accumulation `‖|φ⟩ - |ψ⟩‖ ≤ √(2 ∑ δ_i)` and linear norm recursion.
* **Part 2 — Scheme B Local Parent-Hamiltonian Gap Certificate & Degenerate Ground-Space
  Certification (Methods IV.B, Eqs. 20–24, p. 8)**:
  - Spectral characterization of Eq. (20): `H(H - λ I) ≥ 0` iff every nonzero eigenvalue
    of `H ≥ 0` is at least `λ`;
  - Degenerate ground-space overlap certification: `Tr(P_0 ρ) ≥ 1 - Tr(H ρ) / Δ` for any
    arbitrary-dimensional zero-energy ground space `P_0`;
  - Local projector square lower bound Eq. (21) for commuting non-adjacent projectors;
  - Pairwise projector gap equivalence Eq. (22):
    `P Q + Q P + λ (P + Q) ≥ 0 ↔ (P + Q)² ≥ (1 - λ)(P + Q)`;
  - Main Knabe-type gap certificate Eqs. (23)–(24): `H² ≥ (1 - γ) H ⟹ ΔE ≥ 1 - γ`.
* **Part 3 — Cluster-State & GHZ Benchmarks, Mixed-MPS Rank Bound, and Erratum `e002`
  (Sec. II.C, III, IV.B, pp. 3, 5–6, 8)**:
  - Stabilizer / cluster-state commuting projector Hamiltonian (`γ = 0`, `ΔE ≥ 1`),
    plus **confirmed erratum `e002`** (p. 3, Sec. II.C prints `=` instead of `≥` in the
    cluster-state fidelity bound and cites Eq. (3) instead of Eq. (2) for `ε_i`);
  - Arbitrary `N`-qubit GHZ family `|GHZ_φ⟩ = (|0…0⟩ + e^{iφ}|1…1⟩)/√2`: complete
    `φ`-independence of every proper subsystem marginal, exact two-dimensional degenerate
    ground space of `H_GHZ = ∑ (I - Z_i Z_{i+1})/2` with `ΔE ≥ 1`, and exact phase
    recovery via the global string operator `⟨GHZ_φ|σ_x^{⊗ N}|GHZ_φ⟩ = cos φ` and
    `⟨GHZ_φ|σ_y ⊗ σ_x^{⊗(N-1)}|GHZ_φ⟩ = sin φ`;
  - Mixed-MPS block length `κ = ⌈log_d(M D)⌉ + 1` satisfying `M D ≤ d^{κ-1}` and linear
    block count `N - k + 1 ≤ N`.
-/

namespace QatlibQuantumMeasurement.Papers.CramerMPS10

set_option autoImplicit false

/-! ## Part 1: Scheme A Sequential Disentangling and Linear Error Accumulation (Eqs. 1, 11–16) -/

/-- **Eq. (1)**: Given an orthonormal basis `φ : (Fin d × Fin b) → (Fin d × Fin b → ℂ)` of
the first `κ` sites (factored as `Fin d × Fin b` with `b = d^{κ - 1}`), the disentangling
unitary `U = ∑_{s, s'} |s, s'⟩⟨φ_{s, s'}|` has rows `star (φ (s, s'))`. -/
public def disentangleUnitary {d b : ℕ}
    (φ : (Fin d × Fin b) → (Fin d × Fin b → ℂ)) :
    Matrix (Fin d × Fin b) (Fin d × Fin b) ℂ :=
  Matrix.of fun i j => star (φ i j)

/-- Unitarity and exact disentanglement of Eq. (1):
If `{φ_i}` is an orthonormal basis (`∑_k star (φ i k) * φ j k = δ_{ij}` and
`∑_k φ k i * star (φ k j) = δ_{ij}`), then `U = disentangleUnitary φ` is unitary, and for
any pure state `ψ : (Fin d × Fin b) × E → ℂ` whose left block is supported solely on the
`s = 0` frame `{φ (0, s')}` (i.e. `⟨φ (s, s') | ψ(·, e)⟩ = 0` for all `s ≠ 0`),
`(U ⊗ I_E) |ψ⟩ = |0⟩ ⊗ |η⟩` completely disentangles the first qudit. -/
public theorem disentangleUnitary_eq1 {d b : ℕ} [NeZero d] {E : Type*} [Fintype E]
    (φ : (Fin d × Fin b) → (Fin d × Fin b → ℂ))
    (horth : ∀ i j, ∑ k, star (φ i k) * φ j k = if i = j then 1 else 0)
    (hcomp : ∀ i j, ∑ k, φ k i * star (φ k j) = if i = j then 1 else 0) :
    let U := disentangleUnitary φ
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    ∀ (ψ : (Fin d × Fin b) → E → ℂ),
      (∀ (s : Fin d) (s' : Fin b) (e : E), s ≠ 0 → ∑ k, star (φ (s, s') k) * ψ k e = 0) →
      ∃ η : Fin b → E → ℂ,
        ∀ (s : Fin d) (s' : Fin b) (e : E),
          ∑ k, U (s, s') k * ψ k e = (if s = 0 then (1 : ℂ) else 0) * η s' e := by
  intro U
  have hUUh : U * Uᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U,
      disentangleUnitary, Matrix.of_apply, star_star]
    exact horth i j
  have hUhU : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U,
      disentangleUnitary, Matrix.of_apply, star_star]
    exact hcomp i j
  refine ⟨hUUh, hUhU, fun ψ hsupp => ?_⟩
  refine ⟨fun s' e => ∑ k, star (φ (0, s') k) * ψ k e, fun s s' e => ?_⟩
  by_cases hs : s = 0
  · subst hs
    simp [U, disentangleUnitary]
  · simp only [ite_eq_right hs, zero_mul, U, disentangleUnitary, Matrix.of_apply]
    exact hsupp s s' e hs

/-- Exact single-step normalized orthogonal recursion (correcting Eqs. 11–15, p. 7):
If `v_i = (g_i + e_i) / √(1 + ‖e_i‖²)` with `‖g_i‖ = 1`, `⟨g_i, e_i⟩ = 0`, and applying a
unitary `U` yields `U g_i = (g_{i+1} + r_{i+1}) / √(1 + ‖r_{i+1}‖²)` with `‖g_{i+1}‖ = 1`,
`⟨g_{i+1}, r_{i+1}⟩ = 0`, and `U e_i` orthogonal to both `g_{i+1}` and `r_{i+1}`, then
setting `e_{i+1} = r_{i+1} + √(1 + ‖r_{i+1}‖²) • (U e_i)` gives the exact normalized
state `U v_i = (g_{i+1} + e_{i+1}) / √(1 + ‖e_{i+1}‖²)` with exact squared-norm
multiplicative law `1 + ‖e_{i+1}‖² = (1 + ‖r_{i+1}‖²)(1 + ‖e_i‖²)`. -/
public theorem sequential_normalized_recursion {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : Uᴴ * U = 1)
    (g₀ e₀ g₁ r₁ : I → ℂ)
    (hg₀ : ∑ k, Complex.normSq (g₀ k) = 1)
    (hge₀ : star g₀ ⬝ᵥ e₀ = 0)
    (hg₁ : ∑ k, Complex.normSq (g₁ k) = 1)
    (hgr₁ : star g₁ ⬝ᵥ r₁ = 0)
    (hUg₀ : U *ᵥ g₀ = ((Real.sqrt (1 + ∑ k, Complex.normSq (r₁ k)) : ℝ) : ℂ)⁻¹ • (g₁ + r₁))
    (hUe_g₁ : star g₁ ⬝ᵥ (U *ᵥ e₀) = 0)
    (hUe_r₁ : star r₁ ⬝ᵥ (U *ᵥ e₀) = 0) :
    let eps₀ := ∑ k, Complex.normSq (e₀ k)
    let rho₁ := ∑ k, Complex.normSq (r₁ k)
    let e₁ : I → ℂ := r₁ + ((Real.sqrt (1 + rho₁) : ℝ) : ℂ) • (U *ᵥ e₀)
    let eps₁ := ∑ k, Complex.normSq (e₁ k)
    1 + eps₁ = (1 + rho₁) * (1 + eps₀) ∧
    star g₁ ⬝ᵥ e₁ = 0 ∧
    U *ᵥ (((Real.sqrt (1 + eps₀) : ℝ) : ℂ)⁻¹ • (g₀ + e₀)) =
      ((Real.sqrt (1 + eps₁) : ℝ) : ℂ)⁻¹ • (g₁ + e₁) := by
  intro eps₀ rho₁ e₁ eps₁
  have _ := hg₀
  have _ := hge₀
  have _ := hg₁
  have _ := hgr₁
  have heps₀_nn : 0 ≤ eps₀ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hrho₁_nn : 0 ≤ rho₁ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hsum : ∀ v : I → ℂ, (star v ⬝ᵥ v).re = ∑ k, Complex.normSq (v k) := by
    intro v
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hUe_norm : ∑ k, Complex.normSq ((U *ᵥ e₀) k) = eps₀ := by
    have hdot : star (U *ᵥ e₀) ⬝ᵥ (U *ᵥ e₀) = star e₀ ⬝ᵥ e₀ := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
          Matrix.vecMul_one]
    have hre := congrArg Complex.re hdot
    rw [hsum, hsum] at hre
    exact hre
  have hnorm_e₁ : eps₁ = rho₁ + (1 + rho₁) * eps₀ := by
    have hre_e₁ : (star e₁ ⬝ᵥ e₁).re = eps₁ := hsum e₁
    have hUe_dot : (star (U *ᵥ e₀) ⬝ᵥ (U *ᵥ e₀)).re = eps₀ := (hsum (U *ᵥ e₀)).trans hUe_norm
    have hr_dot : (star r₁ ⬝ᵥ r₁).re = rho₁ := hsum r₁
    have hcross2 : star (U *ᵥ e₀) ⬝ᵥ r₁ = 0 := by
      have hconj := congrArg star hUe_r₁
      simp only [star_zero] at hconj
      have hcomm : star (star r₁ ⬝ᵥ (U *ᵥ e₀)) = star (U *ᵥ e₀) ⬝ᵥ r₁ := by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [← hcomm, hconj]
    have hexpand : star e₁ ⬝ᵥ e₁ =
        star r₁ ⬝ᵥ r₁ + (((1 + rho₁ : ℝ) : ℂ)) * (star (U *ᵥ e₀) ⬝ᵥ (U *ᵥ e₀)) := by
      dsimp only [e₁]
      set c : ℂ := ((Real.sqrt (1 + rho₁) : ℝ) : ℂ)
      have hcstar : star c = c := by simp [c]
      have hcsq : c * c = ((1 + rho₁ : ℝ) : ℂ) := by
        dsimp only [c]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      calc star (r₁ + c • (U *ᵥ e₀)) ⬝ᵥ (r₁ + c • (U *ᵥ e₀))
          = (star r₁ + star c • star (U *ᵥ e₀)) ⬝ᵥ (r₁ + c • (U *ᵥ e₀)) := by
              simp [star_add, star_smul]
        _ = star r₁ ⬝ᵥ r₁ + c * (star r₁ ⬝ᵥ (U *ᵥ e₀)) +
              star c * (star (U *ᵥ e₀) ⬝ᵥ r₁) + (star c * c) * (star (U *ᵥ e₀) ⬝ᵥ (U *ᵥ e₀)) := by
              simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
                smul_eq_mul]
              ring
        _ = star r₁ ⬝ᵥ r₁ + ((1 + rho₁ : ℝ) : ℂ) * (star (U *ᵥ e₀) ⬝ᵥ (U *ᵥ e₀)) := by
              rw [hUe_r₁, hcross2, mul_zero, mul_zero, add_zero, add_zero, hcstar, hcsq]
    rw [← hre_e₁, hexpand, Complex.add_re, Complex.re_ofReal_mul, hr_dot, hUe_dot]
  have hmult : 1 + eps₁ = (1 + rho₁) * (1 + eps₀) := by linarith [hnorm_e₁]
  have horth : star g₁ ⬝ᵥ e₁ = 0 := by
    dsimp only [e₁]
    rw [dotProduct_add, dotProduct_smul, hgr₁, hUe_g₁, smul_zero, add_zero]
  refine ⟨hmult, horth, ?_⟩
  have hsqrt_mult : Real.sqrt (1 + eps₁) = Real.sqrt (1 + rho₁) * Real.sqrt (1 + eps₀) := by
    rw [hmult, Real.sqrt_mul (by linarith)]
  have hsqrt_r_ne : ((Real.sqrt (1 + rho₁) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (1 + rho₁) := Real.sqrt_pos.mpr (by linarith)
    exact_mod_cast this.ne'
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, hUg₀, hsqrt_mult, Complex.ofReal_mul, mul_inv,
      smul_add, smul_smul]
  dsimp only [e₁]
  change (((Real.sqrt (1 + eps₀) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 + rho₁) : ℝ) : ℂ)⁻¹) • (g₁ + r₁) +
      ((Real.sqrt (1 + eps₀) : ℝ) : ℂ)⁻¹ • (U *ᵥ e₀) =
      (((Real.sqrt (1 + rho₁) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 + eps₀) : ℝ) : ℂ)⁻¹) •
        (g₁ + (r₁ + ((Real.sqrt (1 + rho₁) : ℝ) : ℂ) • (U *ᵥ e₀)))
  rw [smul_add, smul_add, smul_add, smul_smul]
  have hcancel :
      (((Real.sqrt (1 + rho₁) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 + eps₀) : ℝ) : ℂ)⁻¹) *
        ((Real.sqrt (1 + rho₁) : ℝ) : ℂ) = ((Real.sqrt (1 + eps₀) : ℝ) : ℂ)⁻¹ := by
    rw [mul_comm ((Real.sqrt (1 + rho₁) : ℝ) : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hsqrt_r_ne,
        mul_one]
  rw [hcancel]
  have hcomm :
      ((Real.sqrt (1 + eps₀) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 + rho₁) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (1 + rho₁) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 + eps₀) : ℝ) : ℂ)⁻¹ := mul_comm _ _
  rw [hcomm, add_assoc]

/-- **Confirmed Erratum `e001` (Methods IV.A, Eqs. 11–16, p. 7)**:
1. For the squared-norm error `ε_i = ⟨e_i|e_i⟩` defined on p. 7 (line 483), the exact
   normalized recursion `1 + ε_{i+1}^{cm} = (1 + ε_{i+1})(1 + ε_i^{cm})` strictly violates
   the printed linear bound `ε_{i+1}^{cm} ≤ ε_i^{cm} + ε_{i+1}` whenever `ε_i^{cm}, ε_{i+1} > 0`
   (e.g., `ε_1 = ε_2 = 1 ⟹ ε_2^{cm} = 3 > 2`).
2. For Eq. (11) with unit-norm error `‖e_1‖ = 1` (`|φ⟩ = (|0⟩ + |e_1⟩)/√2`, `|ψ⟩ = |0⟩`),
   the true Euclidean distance `‖|φ⟩ - |ψ⟩‖ = √(2 - √2) ≠ 1 = ‖|e_1⟩‖`, refuting the
   printed equality in Eq. (16). -/
public theorem erratum_e001_schemeA_squared_norm_and_eq16 :
    (∀ a b : ℝ, 0 < a → 0 < b → a + b < (1 + a) * (1 + b) - 1) ∧
    ((1 + (1 : ℝ)) * (1 + 1) - 1 = 3 ∧ (3 : ℝ) > 1 + 1) ∧
    (Real.sqrt ((1 / Real.sqrt 2 - 1) ^ 2 + (1 / Real.sqrt 2) ^ 2) ≠ 1) := by
  refine ⟨fun a b ha hb => by nlinarith, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro heq
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hval : (1 / Real.sqrt 2 - 1) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 := by
    field_simp [hpos2.ne']
    nlinarith [hsq2]
  have hsq := congrArg (fun x => x ^ 2) heq
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg (1 / Real.sqrt 2 - 1), sq_nonneg (1 / Real.sqrt 2)]),
      hval, one_pow] at hsq
  have hs1 : Real.sqrt 2 = 1 := by linarith
  have h12 : (1 : ℝ) ^ 2 = 2 := by rw [← hs1, hsq2]
  norm_num at h12

/-- **Repaired Scheme A Linear Error Accumulation (Fidelity Product & Euclidean Distance,
repairing Eqs. 11–16)**:
In terms of the genuine per-step post-selection failure probabilities
`δ_i = ε_i / (1 + ε_i) ∈ [0, 1)` (`i = 0, …, m - 1`):
1. The overall fidelity equals `F = ∏_i (1 - δ_i) = (∏_i (1 + ε_i))⁻¹`;
2. `F ≥ 1 - ∑_i δ_i ≥ 1 - m · δ_max` (linear infidelity accumulation: `1 - F ≤ ∑ δ_i ≤ m δ_max`);
3. For normalized state vectors `|φ⟩, |ψ⟩` with `⟨φ|ψ⟩ = √F ≥ 0`, the Euclidean distance
   satisfies `‖|φ⟩ - |ψ⟩‖² = 2 (1 - √F) ≤ 2 (1 - F) ≤ 2 ∑_i δ_i`. -/
public theorem schemeA_repaired_linear_fidelity_bound {m : ℕ}
    (ε : Fin m → ℝ) (hε : ∀ i, 0 ≤ ε i) :
    let δ : Fin m → ℝ := fun i => ε i / (1 + ε i)
    let F : ℝ := ∏ i : Fin m, (1 - δ i)
    (∀ i, 0 ≤ δ i ∧ δ i < 1) ∧
    F = (∏ i : Fin m, (1 + ε i))⁻¹ ∧
    1 - ∑ i : Fin m, δ i ≤ F ∧
    2 * (1 - Real.sqrt F) ≤ 2 * ∑ i : Fin m, δ i := by
  intro δ F
  have hδ : ∀ i : Fin m, 0 ≤ δ i ∧ δ i < 1 := by
    intro i
    have hpos : 0 < 1 + ε i := by linarith [hε i]
    refine ⟨div_nonneg (hε i) hpos.le, ?_⟩
    rw [div_lt_one hpos]
    linarith
  have h1mδ : ∀ i : Fin m, 1 - δ i = (1 + ε i)⁻¹ := by
    intro i
    have hpos : 0 < 1 + ε i := by linarith [hε i]
    dsimp only [δ]
    field_simp [hpos.ne']
    ring
  have hF_inv : F = (∏ i : Fin m, (1 + ε i))⁻¹ := by
    dsimp only [F]
    simp_rw [h1mδ, Finset.prod_inv_distrib]
  have hF_nonneg : 0 ≤ F := Finset.prod_nonneg fun i _ => by linarith [(hδ i).2]
  have hF_le1 : F ≤ 1 := by
    dsimp only [F]
    exact (Finset.prod_induction (fun i : Fin m => 1 - δ i) (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1,
        (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (by rw [one_mul])⟩)
      ⟨zero_le_one, le_rfl⟩
      (fun i _ => ⟨by linarith [(hδ i).2], by linarith [(hδ i).1]⟩)).2
  have hbern : ∀ (s : Finset (Fin m)), 1 - ∑ i ∈ s, δ i ≤ ∏ i ∈ s, (1 - δ i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hprod_le : ∏ i ∈ s, (1 - δ i) ≤ 1 :=
        (Finset.prod_induction (fun i : Fin m => 1 - δ i) (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
          (fun x y hx hy => ⟨mul_nonneg hx.1 hy.1,
            (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans (by rw [one_mul])⟩)
          ⟨zero_le_one, le_rfl⟩
          (fun i _ => ⟨by linarith [(hδ i).2], by linarith [(hδ i).1]⟩)).2
      nlinarith [(hδ a).1, (hδ a).2, ih, hprod_le]
  have hlin : 1 - ∑ i : Fin m, δ i ≤ F := hbern Finset.univ
  have hF_le_sqrt : F ≤ Real.sqrt F := by
    have h1 : F ^ 2 ≤ F := by nlinarith
    calc F = Real.sqrt (F ^ 2) := (Real.sqrt_sq hF_nonneg).symm
      _ ≤ Real.sqrt F := Real.sqrt_le_sqrt h1
  refine ⟨hδ, hF_inv, hlin, by linarith⟩

/-! ## Part 2: Scheme B Local Parent-Hamiltonian Gap Certificate (Methods IV.B, Eqs. 20–24) -/

/-- Helper: a finite sum of positive semidefinite matrices is positive semidefinite. -/
public theorem posSemidef_finset_sum {I α : Type*} [Fintype I] [DecidableEq I]
    (s : Finset α) (f : α → Matrix I I ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix I I ℂ).PosSemidef)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Helper: every orthogonal matrix projector (`P² = P`, `Pᴴ = P`) is positive semidefinite. -/
public theorem isStarProjection_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℂ} (hP : IsStarProjection P) : P.PosSemidef := by
  have h1 : P = Pᴴ * P := by
    rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  rw [h1]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- **Eq. (20) Spectral Gap Characterization**:
For any positive semidefinite Hermitian Hamiltonian `H` and any real `λ`,
`H (H - λ I) ≥ 0` if and only if every nonzero eigenvalue of `H` is at least `λ`. -/
public theorem gap_iff_hamiltonian_sq_ge_eq20 {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} (hH : H.PosSemidef) (lam : ℝ) :
    (H * (H - (lam : ℂ) • 1)).PosSemidef ↔
      ∀ i : I, hH.isHermitian.eigenvalues i ≠ 0 → lam ≤ hH.isHermitian.eigenvalues i := by
  let U : Matrix I I ℂ := hH.isHermitian.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup I ℂ := hH.isHermitian.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let D : Matrix I I ℂ := Matrix.diagonal (Complex.ofReal ∘ hH.isHermitian.eigenvalues)
  have hspec : H = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.isHermitian.spectral_theorem
  have hquad : H * (H - (lam : ℂ) • 1) =
      U * Matrix.diagonal (fun i : I =>
        ((hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i - lam) : ℝ) : ℂ)) * Uᴴ := by
    have hdiag : D * (D - (lam : ℂ) • 1) =
        Matrix.diagonal (fun i : I =>
          ((hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i - lam) : ℝ) : ℂ)) := by
      have hsubD : D - (lam : ℂ) • (1 : Matrix I I ℂ) =
          Matrix.diagonal (fun i : I => ((hH.isHermitian.eigenvalues i - lam : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [D]
        · simp [D, hij]
      rw [hsubD, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    have hsub : U * (D - (lam : ℂ) • 1) * Uᴴ = H - (lam : ℂ) • 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hUUh, ← hspec]
    calc H * (H - (lam : ℂ) • 1)
        = (U * D * Uᴴ) * (U * (D - (lam : ℂ) • 1) * Uᴴ) := by rw [← hsub, ← hspec]
      _ = U * (D * (Uᴴ * U) * (D - (lam : ℂ) • 1)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (D * (D - (lam : ℂ) • 1)) * Uᴴ := by rw [hUhU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i : I =>
            ((hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i - lam) : ℝ) : ℂ)) *
            Uᴴ := by rw [hdiag]
  have heig_nn : ∀ i : I, 0 ≤ hH.isHermitian.eigenvalues i := hH.eigenvalues_nonneg
  constructor
  · intro hpsd i hne
    have hpos : 0 < hH.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (heig_nn i) (Ne.symm hne)
    let e_i : I → ℂ := fun k => if k = i then 1 else 0
    let v : I → ℂ := U *ᵥ e_i
    have hq := hpsd.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ ((H * (H - (lam : ℂ) • 1)) *ᵥ v) =
        ((hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i - lam) : ℝ) : ℂ) := by
      let M := Matrix.diagonal (fun i : I =>
        ((hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i - lam) : ℝ) : ℂ))
      have hquadM : H * (H - (lam : ℂ) • 1) = U * M * Uᴴ := hquad
      calc star v ⬝ᵥ ((H * (H - (lam : ℂ) • 1)) *ᵥ v)
          = (star e_i ᵥ* Uᴴ) ⬝ᵥ ((U * M * Uᴴ * U) *ᵥ e_i) := by
              dsimp only [v]
              rw [hquadM, Matrix.star_mulVec, Matrix.mulVec_mulVec]
        _ = (star e_i ᵥ* (Uᴴ * (U * M * (Uᴴ * U)))) ⬝ᵥ e_i := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc (U * M) Uᴴ U]
        _ = (star e_i ᵥ* M) ⬝ᵥ e_i := by
              rw [hUhU, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U M, hUhU, Matrix.one_mul]
        _ = ((hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i - lam) : ℝ) : ℂ) := by
              simp only [dotProduct, Matrix.vecMul, M, Matrix.diagonal_apply, e_i, Pi.star_apply]
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hki; simp [hki]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              · intro k _ hki; simp [hki]
              · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hval] at hq
    have hre : 0 ≤ hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i - lam) :=
      (Complex.nonneg_iff.mp hq).1
    nlinarith
  · intro hgap
    rw [hquad]
    have hdiag_psd : (Matrix.diagonal (fun i : I =>
        ((hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i - lam) : ℝ) : ℂ))).PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun i => ?_
      refine Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      by_cases h0 : hH.isHermitian.eigenvalues i = 0
      · simp [h0]
      · exact mul_nonneg (heig_nn i) (sub_nonneg.mpr (hgap i h0))
    have hconj := hdiag_psd.conjTranspose_mul_mul_same Uᴴ
    simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hconj

/-- **Degenerate Ground-Space Overlap Certification (Methods IV.B, p. 8)**:
For any positive semidefinite Hamiltonian `H` whose nonzero eigenvalues are all at least
`Δ > 0` (allowing an arbitrary-dimensional degenerate zero-energy ground space with
projector `P_0`), every density matrix `ρ` satisfies
`Δ * (1 - Re(Tr(P_0 ρ))) ≤ Re(Tr(H ρ))`, hence `Re(Tr(P_0 ρ)) ≥ 1 - Re(Tr(H ρ)) / Δ`. -/
public theorem degenerate_ground_space_certification {I : Type*} [Fintype I] [DecidableEq I]
    {H ρ : Matrix I I ℂ} (hH : H.PosSemidef) (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ i : I, hH.isHermitian.eigenvalues i ≠ 0 → Δ ≤ hH.isHermitian.eigenvalues i) :
    let U : Matrix I I ℂ := hH.isHermitian.eigenvectorUnitary
    let P₀ : Matrix I I ℂ :=
      U * Matrix.diagonal (fun i : I => if hH.isHermitian.eigenvalues i = 0 then (1 : ℂ) else 0) * Uᴴ
    Δ * (1 - (P₀ * ρ).trace.re) ≤ (H * ρ).trace.re ∧
    1 - (H * ρ).trace.re / Δ ≤ (P₀ * ρ).trace.re := by
  intro U P₀
  let ρ' : Matrix I I ℂ := Uᴴ * ρ * U
  have hU_mem : U ∈ Matrix.unitaryGroup I ℂ := hH.isHermitian.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hρ'_psd : ρ'.PosSemidef := hρ.conjTranspose_mul_mul_same U
  have hρ'_diag_nn : ∀ i : I, 0 ≤ (ρ' i i).re := fun i =>
    (Complex.nonneg_iff.mp (hρ'_psd.diag_nonneg)).1
  have hρ'_tr : ∑ i : I, (ρ' i i).re = 1 := by
    have htr : ρ'.trace = 1 := by
      dsimp only [ρ']
      rw [Matrix.trace_mul_cycle, hUUh, Matrix.one_mul, hρtr]
    have hre := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using hre
  have hP0_tr : (P₀ * ρ).trace.re =
      ∑ i : I, if hH.isHermitian.eigenvalues i = 0 then (ρ' i i).re else 0 := by
    have h1 : (P₀ * ρ).trace =
        (Matrix.diagonal (fun i : I => if hH.isHermitian.eigenvalues i = 0 then (1 : ℂ) else 0) *
          ρ').trace := by
      dsimp only [P₀, ρ']
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
      simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · by_cases h0 : hH.isHermitian.eigenvalues i = 0 <;> simp [h0]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hH_tr : (H * ρ).trace.re = ∑ i : I, hH.isHermitian.eigenvalues i * (ρ' i i).re := by
    let D : Matrix I I ℂ := Matrix.diagonal (Complex.ofReal ∘ hH.isHermitian.eigenvalues)
    have hspec : H = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.isHermitian.spectral_theorem
    have h1 : (H * ρ).trace = (D * ρ').trace := by
      calc (H * ρ).trace
          = (U * D * Uᴴ * ρ).trace := by rw [hspec]
        _ = (U * (D * (Uᴴ * ρ))).trace := by simp only [Matrix.mul_assoc]
        _ = (D * (Uᴴ * ρ) * U).trace := Matrix.trace_mul_comm _ _
        _ = (D * ρ').trace := by simp only [ρ', Matrix.mul_assoc]
    rw [h1]
    simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Complex.re_ofReal_mul]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h1mP0 : 1 - (P₀ * ρ).trace.re =
      ∑ i : I, if hH.isHermitian.eigenvalues i = 0 then 0 else (ρ' i i).re := by
    rw [← hρ'_tr, hP0_tr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : hH.isHermitian.eigenvalues i = 0 <;> simp [h0]
  have hineq : Δ * (1 - (P₀ * ρ).trace.re) ≤ (H * ρ).trace.re := by
    rw [h1mP0, hH_tr, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h0 : hH.isHermitian.eigenvalues i = 0
    · simp [h0]
    · simp only [ite_eq_right h0]
      exact mul_le_mul_of_nonneg_right (hgap i h0) (hρ'_diag_nn i)
  refine ⟨hineq, ?_⟩
  have hdiv : 1 - (P₀ * ρ).trace.re ≤ (H * ρ).trace.re / Δ :=
    (le_div_iff₀ hΔ).mpr (by linarith)
  linarith

/-- Helper: the product `P * Q` of two commuting orthogonal projectors is positive semidefinite. -/
private theorem commuting_projectors_mul_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    {P Q : Matrix I I ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hcomm : P * Q = Q * P) :
    (P * Q).PosSemidef := by
  have h1 : P * Q = (P * Q)ᴴ * (P * Q) := by
    rw [Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
        hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
    calc P * Q = (P * P) * (Q * Q) := by rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
      _ = P * (P * Q) * Q := by simp only [Matrix.mul_assoc]
      _ = P * (Q * P) * Q := by rw [hcomm]
      _ = (P * Q) * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = (Q * P) * (P * Q) := by rw [hcomm]
  rw [h1]
  exact Matrix.posSemidef_conjTranspose_mul_self (P * Q)

/-- **Eq. (21) Local Projector Hamiltonian Square Bound**:
Let `H = ∑_{n : Fin M} P_n` where each `P_n` is an orthogonal projector (`P_nᴴ = P_n`, `P_n² = P_n`),
and let `adj : Fin M → Fin M → Prop` be a symmetric irreflexive adjacency relation such that
all non-adjacent pairs commute (`n ≠ m → ¬ adj n m → P_n * P_m = P_m * P_n`). Then
`H² ≥ H + ∑_{n, m : adj n m} (1/2) (P_n P_m + P_m P_n)`. -/
public theorem local_projector_sq_ge_eq21 {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (P : Fin M → Matrix I I ℂ) (hP : ∀ n, IsStarProjection (P n))
    (adj : Fin M → Fin M → Prop) [DecidableRel adj]
    (hsym : ∀ n m, adj n m → adj m n) (hirr : ∀ n, ¬ adj n n)
    (hcomm : ∀ n m, n ≠ m → ¬ adj n m → P n * P m = P m * P n) :
    let H : Matrix I I ℂ := ∑ n : Fin M, P n
    let A : Matrix I I ℂ :=
      ∑ n : Fin M, ∑ m : Fin M,
        if adj n m then ((1 / 2 : ℝ) : ℂ) • (P n * P m + P m * P n) else 0
    (H * H - (H + A)).PosSemidef := by
  intro H A
  have hA_eq : A = ∑ n : Fin M, ∑ m : Fin M, if adj n m then P n * P m else 0 := by
    dsimp only [A]
    have hsplit : ∀ n m : Fin M,
        (if adj n m then ((1 / 2 : ℝ) : ℂ) • (P n * P m + P m * P n) else 0) =
        (if adj n m then ((1 / 2 : ℝ) : ℂ) • (P n * P m) else 0) +
        (if adj n m then ((1 / 2 : ℝ) : ℂ) • (P m * P n) else 0) := by
      intro n m; by_cases h : adj n m <;> simp [h, smul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap :
        (∑ n : Fin M, ∑ m : Fin M, if adj n m then ((1 / 2 : ℝ) : ℂ) • (P m * P n) else 0) =
        ∑ n : Fin M, ∑ m : Fin M, if adj n m then ((1 / 2 : ℝ) : ℂ) • (P n * P m) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      have hiff : adj m n ↔ adj n m := ⟨hsym m n, hsym n m⟩
      simp [hiff]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : adj n m
    · simp only [ite_eq_left h, ← add_smul]
      have : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
      rw [this, one_smul]
    · simp [h]
  have hdiff : H * H - (H + A) =
      ∑ n : Fin M, ∑ m : Fin M, if n ≠ m ∧ ¬ adj n m then P n * P m else 0 := by
    rw [hA_eq]
    have hHH : H * H = ∑ n : Fin M, ∑ m : Fin M, P n * P m := by
      dsimp only [H]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    have hH_diag : H = ∑ n : Fin M, ∑ m : Fin M, if n = m then P n * P m else 0 := by
      dsimp only [H]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_eq_single n]
      · simp [(hP n).isIdempotentElem.eq]
      · intro m _ hmn; simp [Ne.symm hmn]
      · intro hn; exact absurd (Finset.mem_univ n) hn
    rw [hHH, hH_diag]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hnm : n = m
    · subst hnm
      simp [hirr n]
    · by_cases hadj : adj n m <;> simp [hnm, hadj]
  rw [hdiff]
  refine posSemidef_finset_sum Finset.univ _ fun n _ =>
    posSemidef_finset_sum Finset.univ _ fun m _ => ?_
  by_cases h : n ≠ m ∧ ¬ adj n m
  · rw [ite_eq_left h]
    exact commuting_projectors_mul_posSemidef (hP n) (hP m) (hcomm n m h.1 h.2)
  · rw [ite_eq_right h]
    exact Matrix.PosSemidef.zero

/-- **Eq. (22) Pairwise Projector Overlap Equivalence**:
For any two orthogonal projectors `P, Q` and any real scalar `λ`:
`P Q + Q P + λ (P + Q) ≥ 0  ↔  (P + Q)² ≥ (1 - λ)(P + Q)`. -/
public theorem projector_pair_overlap_iff_eq22 {I : Type*} [Fintype I] [DecidableEq I]
    {P Q : Matrix I I ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) (lam : ℝ) :
    (P * Q + Q * P + (lam : ℂ) • (P + Q)).PosSemidef ↔
      ((P + Q) * (P + Q) - ((1 - lam : ℝ) : ℂ) • (P + Q)).PosSemidef := by
  have heq : P * Q + Q * P + (lam : ℂ) • (P + Q) =
      (P + Q) * (P + Q) - ((1 - lam : ℝ) : ℂ) • (P + Q) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq,
        Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  rw [heq]

/-- **Eqs. (23)–(24) Main Knabe-Type Local Gap Certificate**:
Let `H = ∑_{n : Fin M} P_n` be a sum of orthogonal projectors with non-adjacent pairs
commuting (`n ≠ m → ¬ adj n m → [P_n, P_m] = 0`). Suppose for every adjacent pair
`adj n m`, `γ n m = γ m n` satisfies the local pairwise bound
`P_n P_m + P_m P_n + γ n m • (P_n + P_m) ≥ 0` (Eq. 22), and let
`γ_max ≥ ∑_{m : adj n m} γ n m` for every `n` (Eq. 24). Then:
1. `H² ≥ (1 - γ_max) H` (Eq. 23);
2. Every nonzero eigenvalue of `H` is at least `1 - γ_max`, i.e., **`ΔE ≥ 1 - γ_max`**! -/
public theorem local_gap_lower_bound_eq23_eq24 {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (P : Fin M → Matrix I I ℂ) (hP : ∀ n, IsStarProjection (P n))
    (adj : Fin M → Fin M → Prop) [DecidableRel adj]
    (hsym : ∀ n m, adj n m → adj m n) (hirr : ∀ n, ¬ adj n n)
    (hcomm : ∀ n m, n ≠ m → ¬ adj n m → P n * P m = P m * P n)
    (γ : Fin M → Fin M → ℝ) (hγsym : ∀ n m, γ n m = γ m n)
    (hpair : ∀ n m, adj n m → (P n * P m + P m * P n + (γ n m : ℂ) • (P n + P m)).PosSemidef)
    (γ_max : ℝ) (hγmax : ∀ n : Fin M, (∑ m : Fin M, if adj n m then γ n m else 0) ≤ γ_max) :
    let H : Matrix I I ℂ := ∑ n : Fin M, P n
    have hH : H.PosSemidef :=
      posSemidef_finset_sum Finset.univ _ fun n _ => isStarProjection_posSemidef (hP n)
    (H * (H - ((1 - γ_max : ℝ) : ℂ) • 1)).PosSemidef ∧
    (∀ i : I, hH.isHermitian.eigenvalues i ≠ 0 → 1 - γ_max ≤ hH.isHermitian.eigenvalues i) := by
  intro H hH
  let A : Matrix I I ℂ :=
    ∑ n : Fin M, ∑ m : Fin M,
      if adj n m then ((1 / 2 : ℝ) : ℂ) • (P n * P m + P m * P n) else 0
  let B : Matrix I I ℂ :=
    ∑ n : Fin M, ∑ m : Fin M,
      if adj n m then (((γ n m / 2 : ℝ) : ℂ)) • (P n + P m) else 0
  have h1 : (H * H - (H + A)).PosSemidef :=
    local_projector_sq_ge_eq21 P hP adj hsym hirr hcomm
  have h2 : (A + B).PosSemidef := by
    have hAB : A + B = ∑ n : Fin M, ∑ m : Fin M,
        if adj n m then
          ((1 / 2 : ℝ) : ℂ) • (P n * P m + P m * P n + (γ n m : ℂ) • (P n + P m))
        else 0 := by
      dsimp only [A, B]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : adj n m
      · simp only [ite_eq_left h, smul_add, smul_smul]
        have hcoef : ((γ n m / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * (γ n m : ℂ) := by
          push_cast; ring
        rw [hcoef]
      · simp [h]
    rw [hAB]
    refine posSemidef_finset_sum Finset.univ _ fun n _ =>
      posSemidef_finset_sum Finset.univ _ fun m _ => ?_
    by_cases h : adj n m
    · rw [ite_eq_left h]
      exact (hpair n m h).smul (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)
    · rw [ite_eq_right h]
      exact Matrix.PosSemidef.zero
  have hB_eq : B = ∑ n : Fin M, ((∑ m : Fin M, if adj n m then γ n m else 0 : ℝ) : ℂ) • P n := by
    dsimp only [B]
    have hsplit : ∀ n m : Fin M,
        (if adj n m then ((γ n m / 2 : ℝ) : ℂ) • (P n + P m) else 0) =
        (if adj n m then ((γ n m / 2 : ℝ) : ℂ) • P n else 0) +
        (if adj n m then ((γ n m / 2 : ℝ) : ℂ) • P m else 0) := by
      intro n m; by_cases h : adj n m <;> simp [h, smul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap :
        (∑ n : Fin M, ∑ m : Fin M, if adj n m then ((γ n m / 2 : ℝ) : ℂ) • P m else 0) =
        ∑ n : Fin M, ∑ m : Fin M, if adj n m then ((γ n m / 2 : ℝ) : ℂ) • P n else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      have hiff : adj m n ↔ adj n m := ⟨hsym m n, hsym n m⟩
      simp [hiff, hγsym m n]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_add_distrib, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : adj n m
    · simp only [ite_eq_left h, ← add_smul]
      congr 1
      push_cast; ring
    · simp [h]
  have h3 : ((γ_max : ℂ) • H - B).PosSemidef := by
    rw [hB_eq]
    have hrew : (γ_max : ℂ) • H -
        ∑ n : Fin M, ((∑ m : Fin M, if adj n m then γ n m else 0 : ℝ) : ℂ) • P n =
        ∑ n : Fin M, (((γ_max - ∑ m : Fin M, if adj n m then γ n m else 0 : ℝ) : ℂ)) • P n := by
      dsimp only [H]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_sub, sub_smul]
    rw [hrew]
    refine posSemidef_finset_sum Finset.univ _ fun n _ => ?_
    exact (isStarProjection_posSemidef (hP n)).smul
      (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hγmax n), rfl⟩)
  have hmain : (H * (H - ((1 - γ_max : ℝ) : ℂ) • 1)).PosSemidef := by
    have hident : H * (H - ((1 - γ_max : ℝ) : ℂ) • 1) =
        (H * H - (H + A)) + (A + B) + ((γ_max : ℂ) • H - B) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Complex.ofReal_sub, Complex.ofReal_one,
          sub_smul, one_smul]
      abel
    rw [hident]
    exact (h1.add h2).add h3
  exact ⟨hmain, (gap_iff_hamiltonian_sq_ge_eq20 hH (1 - γ_max)).mp hmain⟩

/-! ## Part 3: Cluster-State & GHZ Benchmarks, Mixed-MPS Rank, and Erratum `e002`
(Secs. II.C, III, IV.B, pp. 3, 5–6, 8) -/

/-- **Sec. II.C Stabilizer / Cluster-State Parent Hamiltonian (`ΔE ≥ 1`)**:
Given any family of pairwise-commuting Hermitian involutions `K_n` (`K_nᴴ = K_n`, `K_n² = 1`,
`K_n K_m = K_m K_n`), such as the linear cluster-state stabilizers `Z_{i-1} X_i Z_{i+1}`,
the local operators `h_n = (1 - K_n) / 2` are pairwise-commuting orthogonal projectors, so
`H = ∑ h_n` satisfies `H² ≥ H` (`γ = 0`, `ΔE ≥ 1`). -/
public theorem stabilizer_hamiltonian_gap_one {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (K : Fin M → Matrix I I ℂ)
    (hKH : ∀ n, (K n).IsHermitian)
    (hKsq : ∀ n, K n * K n = 1)
    (hKcomm : ∀ n m, K n * K m = K m * K n) :
    let h : Fin M → Matrix I I ℂ := fun n => ((1 / 2 : ℝ) : ℂ) • (1 - K n)
    let H : Matrix I I ℂ := ∑ n : Fin M, h n
    (∀ n, IsStarProjection (h n)) ∧
    (∀ n m, h n * h m = h m * h n) ∧
    (H * (H - 1)).PosSemidef ∧
    ∀ (hH : H.PosSemidef) (i : I),
      hH.isHermitian.eigenvalues i ≠ 0 → 1 ≤ hH.isHermitian.eigenvalues i := by
  intro h H
  have hproj : ∀ n, IsStarProjection (h n) := by
    intro n
    refine ⟨?_, ?_⟩
    · change h n * h n = h n
      dsimp only [h]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, hKsq n]
      simp only [Matrix.one_mul, Matrix.mul_one]
      have hsub : (1 : Matrix I I ℂ) - K n - (K n - 1) = (2 : ℂ) • (1 - K n) := by
        rw [smul_sub, two_smul, two_smul]; abel
      rw [hsub, smul_smul]
      have : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [this]
    · change (h n)ᴴ = h n
      dsimp only [h]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          (hKH n).eq, Complex.star_def, Complex.conj_ofReal]
  have hcomm : ∀ n m, h n * h m = h m * h n := by
    intro n m
    dsimp only [h]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    congr 2
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hKcomm n m]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have hgap := local_gap_lower_bound_eq23_eq24 h hproj (fun _ _ => False)
    (fun _ _ hf => hf) (fun _ hf => hf) (fun n m _ _ => hcomm n m)
    (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ hf => False.elim hf)
    0 (by intro n; simp)
  refine ⟨hproj, hcomm, ?_, fun hH i hi => ?_⟩
  · simpa using hgap.1
  · simpa using (gap_iff_hamiltonian_sq_ge_eq20 hH 1).mp (by simpa using hgap.1) i hi

/-- **Confirmed Erratum `e002` (Sec. II.C, p. 3, lines 174–175)**:
Page 3 prints the cluster-state fidelity bound as an equality
`⟨ψ_CS|ρ̂|ψ_CS⟩ = 1 - ∑_i (tr[ĥ_i σ̂_i] + ε_i)` instead of `≥` (and cites Eq. 3 instead of
Eq. 2 for `ε_i`). When the laboratory state is the exact cluster state (`⟨ψ_CS|ρ̂|ψ_CS⟩ = 1`,
`tr[ĥ_i σ̂_i] = 0`) with any positive local tomography budget `ε_i > 0`, LHS `= 1 > 1 - ∑ ε_i = RHS`. -/
public theorem erratum_e002_cluster_fidelity_equality_false {M : ℕ} (hM : 0 < M)
    (ε : Fin M → ℝ) (hε : ∀ i, 0 < ε i) :
    (1 : ℝ) ≠ 1 - ∑ i : Fin M, (0 + ε i) ∧
    1 - ∑ i : Fin M, (0 + ε i) < 1 := by
  have hsum_pos : 0 < ∑ i : Fin M, (0 + ε i) := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => by linarith [hε i]) hne
  exact ⟨by linarith, by linarith⟩

/-! ### Arbitrary `N`-Qubit GHZ Family: Degenerate Ground Space, Indistinguishable Marginals,
and Global String Operator `σ_x^{⊗ N}` (Methods IV.B, p. 8) -/

/-- `N`-qubit computational basis bitstrings `Fin N → Bool`. -/
public abbrev QubitBits (N : ℕ) : Type := Fin N → Bool

/-- All-zeros and all-ones computational basis states. -/
public def allFalse (N : ℕ) : QubitBits N := fun _ => false
public def allTrue (N : ℕ) : QubitBits N := fun _ => true

/-- `N`-qubit GHZ state vector `|GHZ_φ⟩ = (|0…0⟩ + e^{iφ} |1…1⟩) / √2` (p. 8). -/
public noncomputable def ghzVec (N : ℕ) (φ : ℝ) (x : QubitBits N) : ℂ :=
  if x = allFalse N then ((1 / Real.sqrt 2 : ℝ) : ℂ)
  else if x = allTrue N then Complex.exp (Complex.I * (φ : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
  else 0

/-- Pure-state density matrix `|ψ⟩⟨ψ|`. -/
public def pureKetBra {I : Type*} (ψ : I → ℂ) : Matrix I I ℂ :=
  Matrix.of fun x y => ψ x * star (ψ y)

/-- Reduced density matrix of `ρ` on a subset `A ⊆ Fin N` (tracing out `Aᶜ`). -/
public def reducedOnSubset {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (QubitBits N) (QubitBits N) ℂ) :
    Matrix (QubitBits N) (QubitBits N) ℂ :=
  Matrix.of fun x y =>
    if (∀ i, i ∉ A → x i = false) ∧ (∀ i, i ∉ A → y i = false) then
      ∑ z : QubitBits N,
        if (∀ i ∈ A, z i = false) then
          ρ (fun i => if i ∈ A then x i else z i) (fun i => if i ∈ A then y i else z i)
        else 0
    else 0

/-- Global `X`-string operator `S_X = σ_x^{⊗ N}` flipping every qubit (`|x⟩ ↦ |¬x⟩`, p. 8). -/
public def stringOpX (N : ℕ) : Matrix (QubitBits N) (QubitBits N) ℂ :=
  Matrix.of fun x y => if x = fun i => !(y i) then 1 else 0

/-- Global `Y X … X` string operator `σ_y ⊗ σ_x^{⊗ (N - 1)}` for full phase determination. -/
public def stringOpYX {N : ℕ} (hN : 0 < N) : Matrix (QubitBits N) (QubitBits N) ℂ :=
  Matrix.of fun x y =>
    if x = fun i => !(y i) then
      (if y ⟨0, hN⟩ then -Complex.I else Complex.I)
    else 0

/-- Adjacent `ZZ` projector `P_i = (I - Z_i Z_{i+1}) / 2` penalizing domain walls
`x(i) ≠ x(i + 1)` on an `N`-qubit chain. -/
public def ghzBondProj (N : ℕ) (i : Fin (N - 1)) (hN : 2 ≤ N) :
    Matrix (QubitBits N) (QubitBits N) ℂ :=
  Matrix.diagonal fun x =>
    if x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ then 0 else 1

/-- **Complete GHZ Benchmark Theorem (Methods IV.B, p. 8)**:
For any `N ≥ 2` qubits and any phase `φ ∈ ℝ`:
1. `|GHZ_φ⟩` is normalized (`∑ |ψ_x|² = 1`);
2. Every proper subsystem marginal `A ⊊ Fin N` of `|GHZ_φ⟩⟨GHZ_φ|` is **completely
   independent of `φ`** (`reducedOnSubset A (pureKetBra (ghzVec N φ₁)) = reducedOnSubset A (pureKetBra (ghzVec N φ₂))`),
   so local tomography alone cannot distinguish members of the GHZ family;
3. The nearest-neighbor parent Hamiltonian `H_GHZ = ∑_{i=0}^{N-2} (I - Z_i Z_{i+1})/2`
   is a sum of pairwise-commuting orthogonal projectors with spectral gap `ΔE ≥ 1`
   (`H_GHZ (H_GHZ - I) ≥ 0`) and exact 2-dimensional zero-energy ground space
   `{x | H_GHZ x x = 0} = {allFalse N, allTrue N}`;
4. Measuring the global string operator `S_X = σ_x^{⊗ N}` yields **`⟨GHZ_φ|S_X|GHZ_φ⟩ = cos φ`**
   (and `⟨GHZ_φ|σ_y ⊗ σ_x^{⊗(N-1)}|GHZ_φ⟩ = -sin φ`), lifting the ground-space phase ambiguity. -/
public theorem ghz_family_complete_benchmark {N : ℕ} (hN : 2 ≤ N) :
    (∀ φ : ℝ, ∑ x : QubitBits N, Complex.normSq (ghzVec N φ x) = 1) ∧
    (∀ (A : Finset (Fin N)), A ≠ Finset.univ → ∀ φ₁ φ₂ : ℝ,
      reducedOnSubset A (pureKetBra (ghzVec N φ₁)) =
        reducedOnSubset A (pureKetBra (ghzVec N φ₂))) ∧
    (let P : Fin (N - 1) → Matrix (QubitBits N) (QubitBits N) ℂ := fun i => ghzBondProj N i hN
     let H : Matrix (QubitBits N) (QubitBits N) ℂ := ∑ i : Fin (N - 1), P i
     (∀ i, IsStarProjection (P i)) ∧
     (H * (H - 1)).PosSemidef ∧
     (∀ x : QubitBits N, H x x = 0 ↔ x = allFalse N ∨ x = allTrue N)) ∧
    (∀ φ : ℝ,
      (star (ghzVec N φ) ⬝ᵥ (stringOpX N *ᵥ ghzVec N φ)) = (Real.cos φ : ℂ) ∧
      (star (ghzVec N φ) ⬝ᵥ (stringOpYX (by omega : 0 < N) *ᵥ ghzVec N φ)) =
        (Real.sin φ : ℂ)) := by
  have hne01 : allFalse N ≠ allTrue N := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [allFalse, allTrue] at h0
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, ← sq, hsq2]
  have hnorm : ∀ φ : ℝ, ∑ x : QubitBits N, Complex.normSq (ghzVec N φ x) = 1 := by
    intro φ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (allFalse N))]
    have hmem1 : allTrue N ∈ Finset.univ.erase (allFalse N) :=
      Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase (allFalse N)) _ hmem1]
    have hrest : ∑ x ∈ (Finset.univ.erase (allFalse N)).erase (allTrue N),
        Complex.normSq (ghzVec N φ x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have h1 : x ≠ allTrue N := Finset.ne_of_mem_erase hx
      have h0 : x ≠ allFalse N := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      simp [ghzVec, h0, h1]
    rw [hrest, add_zero]
    have h0 : Complex.normSq (ghzVec N φ (allFalse N)) = 1 / 2 := by
      simp [ghzVec, Complex.normSq_ofReal]
    have h1 : Complex.normSq (ghzVec N φ (allTrue N)) = 1 / 2 := by
      simp only [ghzVec, ite_eq_right hne01.symm, ↓reduceIte, Complex.normSq_mul,
        Complex.normSq_ofReal, hinv2]
      have hexp : Complex.normSq (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
        rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
      rw [hexp, one_mul]
    rw [h0, h1]; norm_num
  have hmarg : ∀ (A : Finset (Fin N)), A ≠ Finset.univ → ∀ φ₁ φ₂ : ℝ,
      reducedOnSubset A (pureKetBra (ghzVec N φ₁)) =
        reducedOnSubset A (pureKetBra (ghzVec N φ₂)) := by
    intro A hAne φ₁ φ₂
    have hex_out : ∃ j : Fin N, j ∉ A := by
      by_contra hall
      push Not at hall
      apply hAne
      ext j; simp [hall j]
    rcases hex_out with ⟨j₀, hj₀⟩
    ext x y
    simp only [reducedOnSubset, Matrix.of_apply]
    split_ifs with hxy
    · refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · set u : QubitBits N := fun i => if i ∈ A then x i else z i
        set v : QubitBits N := fun i => if i ∈ A then y i else z i
        have huv_j : u j₀ = v j₀ := by simp [u, v, hj₀]
        simp only [pureKetBra, Matrix.of_apply]
        by_cases hu0 : u = allFalse N
        · have hv1 : v ≠ allTrue N := by
            intro hv1
            have h1 := congrFun hu0 j₀
            have h2 := congrFun hv1 j₀
            rw [huv_j] at h1
            simp [allFalse, allTrue] at h1 h2
            rw [h1] at h2; cases h2
          by_cases hv0 : v = allFalse N
          · simp [ghzVec, hu0, hv0]
          · simp [ghzVec, hu0, hv0, hv1]
        · by_cases hu1 : u = allTrue N
          · have hv0 : v ≠ allFalse N := by
              intro hv0
              have h1 := congrFun hu1 j₀
              have h2 := congrFun hv0 j₀
              rw [huv_j] at h1
              simp [allFalse, allTrue] at h1 h2
              rw [h1] at h2; cases h2
            by_cases hv1 : v = allTrue N
            · have hphase : ∀ φ : ℝ,
                  Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
                intro φ
                rw [Complex.star_def, Complex.mul_conj]
                have hexp : Complex.normSq (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
                  rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
                rw [hexp, Complex.ofReal_one]
              simp only [ghzVec, ite_eq_right hu0, ite_eq_left hu1, ite_eq_right hv0,
                ite_eq_left hv1, star_mul']
              have hcalc : ∀ φ : ℝ,
                  Complex.exp (Complex.I * (φ : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                    (star (Complex.exp (Complex.I * (φ : ℂ))) * star ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
                  ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
                intro φ
                calc Complex.exp (Complex.I * (φ : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                      (star (Complex.exp (Complex.I * (φ : ℂ))) * star ((1 / Real.sqrt 2 : ℝ) : ℂ))
                    = (Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ)))) *
                        (((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
                  _ = ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
                        rw [hphase φ, one_mul]
              rw [hcalc φ₁, hcalc φ₂]
            · simp [ghzVec, hu1, hv0, hv1]
          · simp [ghzVec, hu0, hu1]
      · rfl
    · rfl
  have hham :
      let P : Fin (N - 1) → Matrix (QubitBits N) (QubitBits N) ℂ := fun i => ghzBondProj N i hN
      let H : Matrix (QubitBits N) (QubitBits N) ℂ := ∑ i : Fin (N - 1), P i
      (∀ i, IsStarProjection (P i)) ∧
      (H * (H - 1)).PosSemidef ∧
      (∀ x : QubitBits N, H x x = 0 ↔ x = allFalse N ∨ x = allTrue N) := by
    intro P H
    have hP : ∀ i, IsStarProjection (P i) := by
      intro i
      refine ⟨?_, ?_⟩
      · change P i * P i = P i
        ext x y
        simp only [P, ghzBondProj, Matrix.mul_diagonal, Matrix.diagonal_apply]
        by_cases hxy : x = y
        · subst hxy; split_ifs <;> simp
        · simp [hxy]
      · change (P i)ᴴ = P i
        ext x y
        simp only [P, ghzBondProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hxy : x = y
        · subst hxy; split_ifs <;> simp
        · simp [hxy, Ne.symm hxy]
    have hcomm : ∀ i j, P i * P j = P j * P i := by
      intro i j
      ext x y
      simp only [P, ghzBondProj, Matrix.diagonal_mul_diagonal]
      by_cases hxy : x = y
      · subst hxy; simp [mul_comm]
      · simp [hxy]
    have hgap := local_gap_lower_bound_eq23_eq24 P hP (fun _ _ => False)
      (fun _ _ hf => hf) (fun _ hf => hf) (fun i j _ _ => hcomm i j)
      (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ hf => False.elim hf)
      0 (by intro i; simp)
    refine ⟨hP, by simpa using hgap.1, fun x => ?_⟩
    have hHxx : H x x = ∑ i : Fin (N - 1),
        (if x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ then (0 : ℂ) else 1) := by
      simp only [H, P, Matrix.sum_apply, ghzBondProj, Matrix.diagonal_apply_eq]
    rw [hHxx]
    have hre_iff : (∑ i : Fin (N - 1),
        (if x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ then (0 : ℂ) else 1)) = 0 ↔
        ∀ i : Fin (N - 1), x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ := by
      constructor
      · intro h0 i
        have hre := congrArg Complex.re h0
        simp only [Complex.re_sum, Complex.zero_re] at hre
        have hnn : ∀ j : Fin (N - 1),
            0 ≤ (if x ⟨j.1, by omega⟩ = x ⟨j.1 + 1, by omega⟩ then (0 : ℂ) else 1).re := by
          intro j; split_ifs <;> norm_num
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp hre i (Finset.mem_univ i)
        by_contra hne
        simp [hne] at hi
      · intro hall
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hall i]
    rw [hre_iff]
    constructor
    · intro hall
      have hconst : ∀ (k : ℕ) (hk : k < N), x ⟨k, hk⟩ = x ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hstep := hall ⟨k, by omega⟩
          simpa using hstep.symm.trans (ih (by omega))
      cases h0 : x ⟨0, by omega⟩
      · left; ext ⟨k, hk⟩; simp [allFalse, hconst k hk, h0]
      · right; ext ⟨k, hk⟩; simp [allTrue, hconst k hk, h0]
    · rintro (rfl | rfl) i <;> simp [allFalse, allTrue]
  have hstring : ∀ φ : ℝ,
      (star (ghzVec N φ) ⬝ᵥ (stringOpX N *ᵥ ghzVec N φ)) = (Real.cos φ : ℂ) ∧
      (star (ghzVec N φ) ⬝ᵥ (stringOpYX (by omega : 0 < N) *ᵥ ghzVec N φ)) =
        (Real.sin φ : ℂ) := by
    intro φ
    have hnot0 : (fun i : Fin N => !(allFalse N i)) = allTrue N := by
      ext i; simp [allFalse, allTrue]
    have hnot1 : (fun i : Fin N => !(allTrue N i)) = allFalse N := by
      ext i; simp [allFalse, allTrue]
    have hmulX : ∀ x : QubitBits N,
        (stringOpX N *ᵥ ghzVec N φ) x = ghzVec N φ (fun i => !(x i)) := by
      intro x
      simp only [Matrix.mulVec, dotProduct, stringOpX, Matrix.of_apply]
      rw [Finset.sum_eq_single (fun i => !(x i))]
      · simp
      · intro y _ hy
        have hne : x ≠ fun i => !(y i) := by
          intro heq
          apply hy
          ext i
          have := congrFun heq i
          simp [this]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmulYX : ∀ x : QubitBits N,
        (stringOpYX (by omega : 0 < N) *ᵥ ghzVec N φ) x =
          (if !(x ⟨0, by omega⟩) then -Complex.I else Complex.I) *
            ghzVec N φ (fun i => !(x i)) := by
      intro x
      simp only [Matrix.mulVec, dotProduct, stringOpYX, Matrix.of_apply]
      rw [Finset.sum_eq_single (fun i => !(x i))]
      · simp
      · intro y _ hy
        have hne : x ≠ fun i => !(y i) := by
          intro heq
          apply hy
          ext i
          have := congrFun heq i
          simp [this]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hhalfC : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, hinv2]; norm_num
    have hstar_exp : star (Complex.exp (Complex.I * (φ : ℂ))) =
        Complex.exp (-(Complex.I * (φ : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    refine ⟨?_, ?_⟩
    · simp only [dotProduct, Pi.star_apply, hmulX]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (allFalse N))]
      have hmem1 : allTrue N ∈ Finset.univ.erase (allFalse N) :=
        Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase (allFalse N)) _ hmem1]
      have hrest : ∑ x ∈ (Finset.univ.erase (allFalse N)).erase (allTrue N),
          star (ghzVec N φ x) * ghzVec N φ (fun i => !(x i)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have h1 : x ≠ allTrue N := Finset.ne_of_mem_erase hx
        have h0 : x ≠ allFalse N := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        simp [ghzVec, h0, h1]
      rw [hrest, add_zero, hnot0, hnot1]
      simp only [ghzVec, ↓reduceIte, ite_eq_right hne01.symm, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      have hcos : (Real.cos φ : ℂ) =
          (Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos, neg_mul]
      rw [hcos]
      have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) =
          Complex.exp (-((φ : ℂ) * Complex.I)) := by
        simpa [Complex.star_def, mul_comm] using hstar_exp
      rw [hconj, mul_comm Complex.I (φ : ℂ)]
      linear_combination
        (Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I))) * hhalfC
    · simp only [dotProduct, Pi.star_apply, hmulYX]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (allFalse N))]
      have hmem1 : allTrue N ∈ Finset.univ.erase (allFalse N) :=
        Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase (allFalse N)) _ hmem1]
      have hrest : ∑ x ∈ (Finset.univ.erase (allFalse N)).erase (allTrue N),
          star (ghzVec N φ x) *
            ((if !(x ⟨0, by omega⟩) then -Complex.I else Complex.I) *
              ghzVec N φ (fun i => !(x i))) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have h1 : x ≠ allTrue N := Finset.ne_of_mem_erase hx
        have h0 : x ≠ allFalse N := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        simp [ghzVec, h0, h1]
      rw [hrest, add_zero, hnot0, hnot1]
      have haf : allFalse N ⟨0, by omega⟩ = false := rfl
      have hat : allTrue N ⟨0, by omega⟩ = true := rfl
      simp only [ghzVec, ↓reduceIte, ite_eq_right hne01.symm, haf, hat, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsin : (Real.sin φ : ℂ) =
          -Complex.I * (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp (-((φ : ℂ) * Complex.I))) / 2 := by
        rw [Complex.ofReal_sin, Complex.sin, neg_mul]
        ring
      rw [hsin]
      have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) =
          Complex.exp (-((φ : ℂ) * Complex.I)) := by
        simpa [Complex.star_def, mul_comm] using hstar_exp
      rw [hconj, mul_comm Complex.I (φ : ℂ)]
      linear_combination
        (-Complex.I * (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp (-((φ : ℂ) * Complex.I)))) * hhalfC
  exact ⟨hnorm, hmarg, hham, hstring⟩

/-- **Sec. II.A & Sec. III Block-Length and Linear Scaling Bounds**:
1. For a mixture of `M ≥ 1` pure MPS each of bond dimension `D ≥ 1` on `d ≥ 2`-level qudits,
   choosing `κ = ⌈log_d(M D)⌉ + 1 = Nat.clog d (M * D) + 1` ensures `M * D ≤ d ^ (κ - 1)`
   so every reduced state of rank `≤ M * D` fits inside the disentangling subspace;
2. The number of contiguous `k`-site blocks on an `N`-site chain (`N ≥ 1, k ≥ 1`) is
   `N - k + 1 ≤ N` (linear in the system size `N`). -/
public theorem mixed_mps_block_length_and_linear_blocks {d M D N k : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) :
    let κ := Nat.clog d (M * D) + 1
    M * D ≤ d ^ (κ - 1) ∧ (1 ≤ N → N - k + 1 ≤ N) := by
  intro κ
  refine ⟨?_, fun hN => by omega⟩
  dsimp only [κ]
  simp only [Nat.add_sub_cancel]
  exact Nat.le_pow_clog (by omega : 1 < d) (M * D)

end QatlibQuantumMeasurement.Papers.CramerMPS10
