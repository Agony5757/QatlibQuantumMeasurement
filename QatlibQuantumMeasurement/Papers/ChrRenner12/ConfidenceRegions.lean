module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.ChrRenner12.PredictionAverage

@[expose] public section

open scoped ComplexOrder Matrix BigOperators
open Filter MeasureTheory Topology

/-!
# Reliable Quantum State Tomography: De Finetti Domination, Confidence Regions,
# Confirmed Erratum `e001`, Pinsker Decay, and Asymptotic Scaling

Extends `QatlibQuantumMeasurement.Papers.ChrRenner12.PredictionAverage` for
Matthias Christandl and Renato Renner, *Reliable Quantum State Tomography*,
arXiv:1108.5329v2 (Phys. Rev. Lett. 109, 120403 (2012)), keeping `PredictionAverage.lean`
untouched:

* **Part 1 — Symmetric-Subspace Dimension Bounds & Operator Lemma 1 (pp. 3, 6, 10)**:
  - `symDim n d = Nat.choose (n + d - 1) n`, proving `symDim n d ≤ (n + 1)^(d - 1)` (Lemma 1)
    and `(1 + symDim (2 * n) D) * symDim n D ≤ (symDim (2 * n) D)^2` (p. 10, line 731);
  - Matrix operator proof of Lemma 1: for any density matrix `ρ` supported on the symmetric
    subspace (`P_sym * ρ * P_sym = ρ`) and de Finetti operator `τ` with `c • τ = P_sym`,
    `(c • τ - ρ).PosSemidef` (`ρ ≤ c τ`).
* **Part 2 — Theorem 1: Measure-Theoretic & Matrix-Operator Reliable Predictions (pp. 3, 7, Eq. 4)**:
  - Measure-theoretic assembly from posterior `ν_{B^n}(x) = c_{B^n}^{-1} ℓ_{B^n}(x)` and
    domination bound to `∑_b p_fail(b) ≤ ε`;
  - Concrete matrix-operator version deriving `∑_b Re Tr[(B_b ⊗ T_b) ρ] ≤ ε` directly from
    `D • τ - ρ ≥ 0`.
* **Part 3 — Corollary 1, Confirmed Erratum `e001`, and Repaired Uniform Confidence Regions
  (pp. 4, 7–10, Eqs. 2–3, 5–6)**:
  - **Confirmed Erratum `e001`**: On p. 9 (lines 628–633 and 701), Christandl and Renner claim
    `max F(tr_K φ, tr_K ψ)^{k'} ≤ exp(-(δ²/2) k')` for states with purified distance
    `P(tr_K φ, tr_K ψ) ≥ δ/2`, and infer `δ² = (2/n)(ln(2/ε) + 2 ln c_{2n, d})` in Corollary 1
    (p. 4 Eq. 3, p. 7 Eq. 5, p. 10 lines 731–735). However, `P = √(1 - F²) = δ/2` gives
    `F² = 1 - δ²/4` (and `F = √(1 - δ²/4)`), and we prove that for EVERY `0 < δ ≤ √2` and EVERY
    `k' ≥ 1`, `exp(-(δ²/2) k') < (F²)^{k'} < F^{k'}`!
  - **Repaired Corollary 1**: Using the exact Uhlmann/monotonicity bound
    `tr[φ^{⊗ k'} ψ^{⊗ k'}] ≤ F(tr_K φ, tr_K ψ)^{2 k'} ≤ (1 - δ²/4)^{k'} ≤ exp(-(δ²/4) k')`,
    setting `k' = n` and **`δ² ≥ (4/n)(ln(2/ε) + 2 ln dim(2n, d²))`** rigorously yields
    `P_fail ≤ ε` for every prior distribution `Q` and pointwise for every adversarial state `x₀`.
* **Part 4 — Independent Measurements, MLE Equivalence, Discrete Pinsker Inequality,
  Asymptotic Scaling, Bloch Covering, and Appendix Results (pp. 4–5, 10–12, 20–22)**:
  - Eq. (7) log-likelihood / MLE equivalence;
  - Discrete KL divergence nonnegativity (`D(p ‖ q) ≥ 0`, equality iff `p = q`, Eq. 9) and
    exact normalization-constant decay sandwich (p. 11);
  - Complete from-first-principles proof of **Pinsker's inequality**
    `(1/2) (∑ |p_i - q_i|)² ≤ D(p ‖ q)` (p. 11) and POVM-seminorm `O(1/√n)` error-bar scaling;
  - Exact asymptotic convergence `δ_n = O(√(d² ln n / n)) → 0`;
  - Footnote [45] Bloch sphere covering bound `4 / Δ²`;
  - Appendix C/D Corollary 5 qubit Holevo Fourier convergence `1 - ℓ(ℓ + 1)/(n + 2) ≤ c_{n,ℓ} ≤ 1`;
  - Appendix A finite-dimensional complex polarization uniqueness (`⟨x, B x⟩ = 0 ∀x ⟹ B = 0`).
-/

namespace QatlibQuantumMeasurement.Papers.ChrRenner12

set_option autoImplicit false

/-! ## Part 1: Symmetric-Subspace Dimension Bounds & Operator Lemma 1 (pp. 3, 6, 10) -/

/-- Dimension `dim(n, d) = (n + d - 1 choose n)` of the symmetric subspace `Sym^n(ℂ^d)`
(Lemma 1, p. 6; in the Letter p. 3, `c_{N, d} = symDim N (d ^ 2)`). -/
public def symDim (n d : ℕ) : ℕ := Nat.choose (n + d - 1) n

/-- Symmetry identity `dim(n, d) = (n + d - 1 choose d - 1)` for `d ≥ 1` (p. 3, p. 7). -/
public theorem symDim_eq_choose_sub (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    symDim n d = Nat.choose (n + d - 1) (d - 1) := by
  unfold symDim
  have hle : n ≤ n + d - 1 := by omega
  have hsub : n + d - 1 - n = d - 1 := by omega
  rw [← Nat.choose_symm hle, hsub]

/-- Positivity of `symDim n d` for `d ≥ 1`. -/
public theorem symDim_pos (n : ℕ) {d : ℕ} (hd : 1 ≤ d) : 0 < symDim n d := by
  unfold symDim
  exact Nat.choose_pos (by omega)

/-- **Lemma 1 (Combinatorial Bound, p. 6)**:
For every `n : ℕ` and `d ≥ 1`, `dim(n, d) = (n + d - 1 choose n) ≤ (n + 1)^(d - 1)`. -/
public theorem symDim_le_pow (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    symDim n d ≤ (n + 1) ^ (d - 1) := by
  rw [symDim_eq_choose_sub n hd]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  clear hd
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * Nat.choose (n + (k + 1)) (k + 1) =
        (n + k + 1) * Nat.choose (n + k) k := by
      have h := Nat.add_one_mul_choose_eq (n + k) k
      simpa [Nat.add_assoc, Nat.mul_comm] using h.symm
    have hstep : (k + 1) * Nat.choose (n + (k + 1)) (k + 1) ≤ (k + 1) * (n + 1) ^ (k + 1) := by
      rw [hmul, pow_succ']
      have hcoef : n + k + 1 ≤ (k + 1) * (n + 1) := by nlinarith
      calc (n + k + 1) * Nat.choose (n + k) k
          ≤ ((k + 1) * (n + 1)) * (n + 1) ^ k := Nat.mul_le_mul hcoef ih
        _ = (k + 1) * ((n + 1) * (n + 1) ^ k) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos k)

/-- **p. 10 Line 731 Combinatorial Domination**:
For every `n ≥ 1` and `D ≥ 2` (in particular `D = d² ≥ 4` for `d ≥ 2`),
`symDim n D + 1 ≤ symDim (2 * n) D` and hence
`(1 + symDim (2 * n) D) * symDim n D ≤ (symDim (2 * n) D) ^ 2`. -/
public theorem symDim_double_dom {n D : ℕ} (hn : 1 ≤ n) (hD : 2 ≤ D) :
    symDim n D + 1 ≤ symDim (2 * n) D ∧
    (1 + symDim (2 * n) D) * symDim n D ≤ (symDim (2 * n) D) ^ 2 := by
  have h1 : symDim n D + 1 ≤ symDim (2 * n) D := by
    rw [symDim_eq_choose_sub n (by omega), symDim_eq_choose_sub (2 * n) (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 2 := ⟨D - 2, by omega⟩
    have hsucc : Nat.choose (n + m + 1 + 1) (m + 1) =
        Nat.choose (n + m + 1) m + Nat.choose (n + m + 1) (m + 1) :=
      Nat.choose_succ_succ (n + m + 1) m
    have hpos : 1 ≤ Nat.choose (n + m + 1) m := Nat.choose_pos (by omega)
    have hmono : Nat.choose (n + m + 1 + 1) (m + 1) ≤ Nat.choose (2 * n + (m + 2) - 1) (m + 1) :=
      Nat.choose_le_choose (m + 1) (by omega)
    have heq1 : n + (m + 2) - 1 = n + m + 1 := by omega
    have heq2 : m + 2 - 1 = m + 1 := by omega
    rw [heq1, heq2]
    omega
  refine ⟨h1, ?_⟩
  nlinarith

/-- Helper: for positive semidefinite complex matrices `A` and `B`, `0 ≤ Re(Tr(A B))`. -/
public theorem trace_mul_posSemidef_re_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Matrix I I ℂ := hA.isHermitian.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup I ℂ := hA.isHermitian.eigenvectorUnitary.2
  let D : Matrix I I ℂ := Matrix.diagonal (Complex.ofReal ∘ hA.isHermitian.eigenvalues)
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  let B' : Matrix I I ℂ := Uᴴ * B * U
  have hB'_psd : B'.PosSemidef := hB.conjTranspose_mul_mul_same U
  have htr : (A * B).trace = (D * B').trace := by
    calc (A * B).trace
        = (U * D * Uᴴ * B).trace := by rw [hspec]
      _ = (U * (D * (Uᴴ * B))).trace := by simp only [Matrix.mul_assoc]
      _ = (D * (Uᴴ * B) * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * B').trace := by simp only [B', Matrix.mul_assoc]
  rw [htr]
  have hsum : (D * B').trace.re = ∑ i : I, hA.isHermitian.eigenvalues i * (B' i i).re := by
    simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Complex.re_ofReal_mul]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hA.eigenvalues_nonneg i) ?_
  exact (Complex.nonneg_iff.mp hB'_psd.diag_nonneg).1

/-- Monotonicity of `Re(Tr(M ·))` under the Loewner order for PSD `M`. -/
public theorem trace_mul_re_le_of_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    {M A B : Matrix I I ℂ} (hM : M.PosSemidef) (hAB : (B - A).PosSemidef) :
    (M * A).trace.re ≤ (M * B).trace.re := by
  have h := trace_mul_posSemidef_re_nonneg hM hAB
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

/-- **Lemma 1 (Operator Domination, p. 6)**:
Let `P_sym` be the orthogonal projector onto the symmetric subspace (`IsStarProjection P_sym`),
let `τ` be the de Finetti operator satisfying the Schur-lemma identity `c • τ = P_sym` (`c > 0`),
and let `ρ` be any density matrix (`ρ.PosSemidef`, `ρ.trace = 1`) supported on `range P_sym`
(`P_sym * ρ * P_sym = ρ`). Then `ρ ≤ P_sym = c • τ`, i.e., `(c • τ - ρ).PosSemidef`. -/
public theorem operator_deFinetti_domination_lemma1 {I : Type*} [Fintype I] [DecidableEq I]
    {P_sym τ ρ : Matrix I I ℂ} {c : ℝ}
    (hPsym : IsStarProjection P_sym) (hschur : (c : ℂ) • τ = P_sym)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hsupp : P_sym * ρ * P_sym = ρ) :
    (P_sym - ρ).PosSemidef ∧ ((c : ℂ) • τ - ρ).PosSemidef := by
  have h1mρ : (1 - ρ).PosSemidef := by
    let U : Matrix I I ℂ := hρ.isHermitian.eigenvectorUnitary
    have hU_mem : U ∈ Matrix.unitaryGroup I ℂ := hρ.isHermitian.eigenvectorUnitary.2
    have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
    let D : Matrix I I ℂ := Matrix.diagonal (Complex.ofReal ∘ hρ.isHermitian.eigenvalues)
    have hspec : ρ = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hρ.isHermitian.spectral_theorem
    have hsum_eig : ∑ i : I, hρ.isHermitian.eigenvalues i = 1 := by
      have htr : ρ.trace = ∑ i : I, ((hρ.isHermitian.eigenvalues i : ℝ) : ℂ) := by
        simpa using hρ.isHermitian.trace_eq_sum_eigenvalues
      have hre := congrArg Complex.re (hρtr.symm.trans htr)
      simpa [Complex.re_sum] using hre.symm
    have heig_le1 : ∀ i : I, hρ.isHermitian.eigenvalues i ≤ 1 := by
      intro i
      rw [← hsum_eig]
      exact Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)
    have hdiag_psd :
        (Matrix.diagonal (fun i : I => ((1 - hρ.isHermitian.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      simp only [Complex.ofReal_re]
      linarith [heig_le1 i]
    have h1mρ_eq : (1 : Matrix I I ℂ) - ρ =
        U * Matrix.diagonal (fun i : I => ((1 - hρ.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have hD : (1 : Matrix I I ℂ) - D =
          Matrix.diagonal (fun i : I => ((1 - hρ.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [D]
        · simp [D, hij]
      rw [← hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUh, ← hspec]
    rw [h1mρ_eq]
    have hconj := hdiag_psd.conjTranspose_mul_mul_same Uᴴ
    simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hconj
  have hP_sub : (P_sym - ρ).PosSemidef := by
    have hconj := h1mρ.conjTranspose_mul_mul_same P_sym
    have hself : P_symᴴ = P_sym := by
      rw [← Matrix.star_eq_conjTranspose]
      exact hPsym.isSelfAdjoint.star_eq
    have heq : P_symᴴ * (1 - ρ) * P_sym = P_sym - ρ := by
      rw [hself, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPsym.isIdempotentElem.eq, hsupp]
    rwa [heq] at hconj
  exact ⟨hP_sub, by rwa [hschur]⟩

/-! ## Part 2: Theorem 1 — Measure-Theoretic & Matrix-Operator Reliable Predictions (Eq. 4) -/

/-- **Theorem 1 (Measure-Theoretic Formulation, Letter p. 3 & Supplemental p. 7, Eq. 4)**:
Let `(Ω, μ)` be a probability measure space (e.g., `P(H ⊗ K)` with Haar measure `dx` or `S(H)`
with Hilbert-Schmidt measure `dσ`), `{ℓ b}` a finite family of nonnegative outcome likelihoods
with `c b = ∫ x, ℓ b x ∂μ`, `∑ b, c b = 1`, and posterior density `ν b x = (c b)⁻¹ * ℓ b x`.
Suppose each outcome `b` satisfies:
1. De Finetti domination `p_fail b ≤ D * ∫ x, ℓ b x * t_fail b x ∂μ` (`D > 0`);
2. Criterion Eq. (4): for every `b` with `c b > 0`, `∫ x, ν b x * t_fail b x ∂μ ≤ ε / D`
   (and for `c b = 0`, `∫ x, ℓ b x * t_fail b x ∂μ = 0`).
Then the outcome-averaged failure probability satisfies **`∑ b, p_fail b ≤ ε`**. -/
public theorem reliable_predictions_theorem1_measure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Outcome : Type*} [Fintype Outcome]
    (ℓ t_fail : Outcome → Ω → ℝ) (p_fail : Outcome → ℝ)
    {D ε : ℝ} (hD : 0 < D)
    (hℓ_nn : ∀ b x, 0 ≤ ℓ b x)
    (hsum_c : ∑ b : Outcome, ∫ x, ℓ b x ∂μ = 1)
    (hdom : ∀ b, p_fail b ≤ D * ∫ x, ℓ b x * t_fail b x ∂μ)
    (hcrit : ∀ b, (0 < ∫ x, ℓ b x ∂μ →
        ∫ x, ((∫ y, ℓ b y ∂μ)⁻¹ * ℓ b x) * t_fail b x ∂μ ≤ ε / D) ∧
      (∫ x, ℓ b x ∂μ = 0 → ∫ x, ℓ b x * t_fail b x ∂μ = 0)) :
    ∑ b : Outcome, p_fail b ≤ ε := by
  let c : Outcome → ℝ := fun b => ∫ x, ℓ b x ∂μ
  have hc_nn : ∀ b, 0 ≤ c b := fun b => integral_nonneg (hℓ_nn b)
  have hterm : ∀ b, p_fail b ≤ c b * ε := by
    intro b
    by_cases hcb : c b = 0
    · have h0 := (hcrit b).2 hcb
      have hp := hdom b
      rw [h0, mul_zero] at hp
      rw [hcb, zero_mul]
      exact hp
    · have hcb_pos : 0 < c b := lt_of_le_of_ne (hc_nn b) (Ne.symm hcb)
      have href := (hcrit b).1 hcb_pos
      have hpull : ∫ x, ((c b)⁻¹ * ℓ b x) * t_fail b x ∂μ =
          (c b)⁻¹ * ∫ x, ℓ b x * t_fail b x ∂μ := by
        have heq : (fun x => ((c b)⁻¹ * ℓ b x) * t_fail b x) =
            fun x => (c b)⁻¹ * (ℓ b x * t_fail b x) := by
          ext x; ring
        rw [heq, integral_const_mul]
      rw [hpull] at href
      have hmul : ∫ x, ℓ b x * t_fail b x ∂μ ≤ c b * (ε / D) := by
        have h1 := mul_le_mul_of_nonneg_left href hcb_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hcb_pos.ne', one_mul] at h1
      calc p_fail b
          ≤ D * ∫ x, ℓ b x * t_fail b x ∂μ := hdom b
        _ ≤ D * (c b * (ε / D)) := mul_le_mul_of_nonneg_left hmul hD.le
        _ = c b * ε := by field_simp [hD.ne']
  calc ∑ b : Outcome, p_fail b
      ≤ ∑ b : Outcome, c b * ε := Finset.sum_le_sum fun b _ => hterm b
    _ = (∑ b : Outcome, c b) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [hsum_c, one_mul]

/-- **Theorem 1 (Matrix-Operator Version, p. 3 & p. 7)**:
Let `{M b}` be positive semidefinite joint measurement-and-test operators on `I`
(modeling `(B^n ⊗ 1_K^{⊗ n}) ⊗ T_{μ_{B^n}}^{fail}`), let `ρ` be the joint state dominated by
`D • τ` (`(D • τ - ρ).PosSemidef`, `D > 0`), and let `q : Outcome → ℝ` (`q b ≥ 0`, `∑ q = 1`)
be the reference outcome distribution with `Re Tr[M b τ] ≤ q b * (ε / D)`. Then
`∑ b, Re Tr[M b ρ] ≤ ε`. -/
public theorem reliable_predictions_theorem1_matrix
    {I Outcome : Type*} [Fintype I] [DecidableEq I] [Fintype Outcome]
    (M : Outcome → Matrix I I ℂ) (ρ τ : Matrix I I ℂ)
    (q : Outcome → ℝ) {D ε : ℝ} (hD : 0 < D)
    (hM : ∀ b, (M b).PosSemidef)
    (hdom : ((D : ℂ) • τ - ρ).PosSemidef)
    (hqn : ∑ b : Outcome, q b = 1)
    (href : ∀ b, (M b * τ).trace.re ≤ q b * (ε / D)) :
    ∑ b : Outcome, (M b * ρ).trace.re ≤ ε := by
  have h1 : ∀ b, (M b * ρ).trace.re ≤ D * (M b * τ).trace.re := by
    intro b
    have h := trace_mul_re_le_of_posSemidef (hM b) hdom
    simpa [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] using h
  have hterm : ∀ b, (M b * ρ).trace.re ≤ q b * ε := by
    intro b
    calc (M b * ρ).trace.re
        ≤ D * (M b * τ).trace.re := h1 b
      _ ≤ D * (q b * (ε / D)) := mul_le_mul_of_nonneg_left (href b) hD.le
      _ = q b * ε := by field_simp [hD.ne']
  calc ∑ b : Outcome, (M b * ρ).trace.re
      ≤ ∑ b : Outcome, q b * ε := Finset.sum_le_sum fun b _ => hterm b
    _ = (∑ b : Outcome, q b) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [hqn, one_mul]

/-! ## Part 3: Corollary 1, Confirmed Erratum `e001`, and Repaired Uniform Confidence Regions
(Letter pp. 3–4 Eqs. 2–3, Supplemental pp. 7–10 Eqs. 5–6) -/

/-- Purified distance `P(F) = √(1 - F²)` in terms of root fidelity `F ∈ [0, 1]` (p. 7). -/
public noncomputable def purifiedDist (F : ℝ) : ℝ := Real.sqrt (1 - F ^ 2)

/-- **Exact Repaired Fidelity-Power Exponential Bound**:
If root fidelity `F ∈ [0, 1]` has purified distance `P(F) = √(1 - F²) ≥ δ / 2` (`0 ≤ δ`),
then `F² ≤ 1 - δ² / 4 ≤ exp(-δ² / 4)` and for every `k' : ℕ`,
`(F ^ 2) ^ k' ≤ exp(-(δ² / 4) * k')`. -/
public theorem fidelity_sq_pow_le_exp_quarter {F δ : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hδ : 0 ≤ δ) (hP : δ / 2 ≤ purifiedDist F) (k' : ℕ) :
    F ^ 2 ≤ 1 - δ ^ 2 / 4 ∧
    (F ^ 2) ^ k' ≤ Real.exp (-(δ ^ 2 / 4) * k') := by
  have h1mF2 : 0 ≤ 1 - F ^ 2 := by nlinarith
  have hPsq : (δ / 2) ^ 2 ≤ 1 - F ^ 2 := by
    have hsq := pow_le_pow_left₀ (by linarith) hP 2
    rwa [purifiedDist, Real.sq_sqrt h1mF2] at hsq
  have hFsq : F ^ 2 ≤ 1 - δ ^ 2 / 4 := by linarith
  refine ⟨hFsq, ?_⟩
  have hle_exp : F ^ 2 ≤ Real.exp (-(δ ^ 2 / 4)) := by
    calc F ^ 2 ≤ 1 - δ ^ 2 / 4 := hFsq
      _ = -(δ ^ 2 / 4) + 1 := by ring
      _ ≤ Real.exp (-(δ ^ 2 / 4)) := Real.add_one_le_exp _
  calc (F ^ 2) ^ k'
      ≤ (Real.exp (-(δ ^ 2 / 4))) ^ k' := pow_le_pow_left₀ (sq_nonneg F) hle_exp k'
    _ = Real.exp ((k' : ℝ) * (-(δ ^ 2 / 4))) := (Real.exp_nat_mul _ k').symm
    _ = Real.exp (-(δ ^ 2 / 4) * k') := by ring_nf

/-- **Confirmed Erratum `e001` (Letter p. 4 Eq. 3; Supplemental p. 7 Eq. 5, p. 9 lines 628–633
and 701, p. 10 lines 731–735)**:
Christandl and Renner define `F(σ, σ') = ‖√σ √σ'‖₁` (root fidelity) and
`P(σ, σ') = √(1 - F(σ, σ')²)` (purified distance). On p. 9 (lines 628–633 and 701), for states
separated by `P(tr_K φ, tr_K ψ) ≥ δ / 2`, they assert
`max F(tr_K φ, tr_K ψ)^{k'} ≤ exp(-(δ² / 2) k')`, and deduce
`δ² = (2 / n) (ln(2 / ε) + 2 ln dim(2n, d²))`.
In fact, when `P = δ / 2` (so `F = √(1 - δ² / 4)` and `F² = 1 - δ² / 4`), for EVERY `0 < δ ≤ √2`
and EVERY `k' ≥ 1`:
1. `exp(-(δ² / 2) * k') < (F ^ 2) ^ k'` (strictly refuting the bound even with the true overlap
   `tr[φ^{⊗ k'} ψ^{⊗ k'}] = F^{2 k'}`), AND
2. `(F ^ 2) ^ k' < F ^ k'` (so the printed `F^{k'} ≤ exp(-(δ² / 2) * k')` fails by an even wider
   margin).
In particular, at `δ = 1, k' = 1`, `exp(-1/2) < 3/4 < √(3/4)`. -/
public theorem erratum_e001_corollary1_exponent_and_radius :
    (∀ (δ : ℝ) (k' : ℕ), 0 < δ → δ ^ 2 ≤ 2 → 1 ≤ k' →
      let F := Real.sqrt (1 - (δ / 2) ^ 2)
      purifiedDist F = δ / 2 ∧
      Real.exp (-(δ ^ 2 / 2) * k') < (F ^ 2) ^ k' ∧
      (F ^ 2) ^ k' < F ^ k') ∧
    (Real.exp (-(1 / 2 : ℝ)) < 3 / 4 ∧ (3 / 4 : ℝ) < Real.sqrt (3 / 4)) := by
  have hmain : ∀ (δ : ℝ) (k' : ℕ), 0 < δ → δ ^ 2 ≤ 2 → 1 ≤ k' →
      let F := Real.sqrt (1 - (δ / 2) ^ 2)
      purifiedDist F = δ / 2 ∧
      Real.exp (-(δ ^ 2 / 2) * k') < (F ^ 2) ^ k' ∧
      (F ^ 2) ^ k' < F ^ k' := by
    intro δ k' hδ_pos hδ_sq hk' F
    have hx_pos : 0 < δ ^ 2 / 4 := by positivity
    have hx_le : δ ^ 2 / 4 ≤ 1 / 2 := by linarith
    have h1mx_pos : 0 < 1 - (δ / 2) ^ 2 := by linarith
    have hFsq : F ^ 2 = 1 - δ ^ 2 / 4 := by
      dsimp only [F]
      rw [Real.sq_sqrt h1mx_pos.le]
      ring
    have hP : purifiedDist F = δ / 2 := by
      rw [purifiedDist, hFsq]
      have h1 : 1 - (1 - δ ^ 2 / 4) = (δ / 2) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (by linarith)]
    have hbase : Real.exp (-(δ ^ 2 / 2)) < F ^ 2 := by
      rw [hFsq]
      set x : ℝ := δ ^ 2 / 4
      have hexpx : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
      have hexp2x : (x + 1) ^ 2 ≤ Real.exp (2 * x) := by
        calc (x + 1) ^ 2 ≤ (Real.exp x) ^ 2 := pow_le_pow_left₀ (by linarith) hexpx 2
          _ = Real.exp (2 * x) := by rw [sq, ← Real.exp_add]; ring_nf
      have hprod : 1 < (1 - x) * Real.exp (2 * x) := by
        have hpoly : 1 < (1 - x) * (x + 1) ^ 2 := by
          have hrem : (1 - x) * (x + 1) ^ 2 - 1 = x * (1 - x - x ^ 2) := by ring
          have hpos2 : 0 < 1 - x - x ^ 2 := by nlinarith
          have hmul_pos : 0 < x * (1 - x - x ^ 2) := mul_pos hx_pos hpos2
          linarith
        have hmul : (1 - x) * (x + 1) ^ 2 ≤ (1 - x) * Real.exp (2 * x) :=
          mul_le_mul_of_nonneg_left hexp2x (by linarith)
        linarith
      have hneg : -(δ ^ 2 / 2) = -(2 * x) := by dsimp only [x]; ring
      rw [hneg, Real.exp_neg]
      have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos _
      rw [inv_lt_iff_one_lt_mul₀ hexp_pos]
      linarith
    have hpow_lt : Real.exp (-(δ ^ 2 / 2) * k') < (F ^ 2) ^ k' := by
      have hexp_pow : Real.exp (-(δ ^ 2 / 2) * k') = (Real.exp (-(δ ^ 2 / 2))) ^ k' := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hexp_pow]
      exact pow_lt_pow_left₀ hbase (Real.exp_pos _).le (by omega)
    have hF_pos : 0 < F := Real.sqrt_pos.mpr h1mx_pos
    have hF_lt1 : F < 1 := by
      have h1 : F ^ 2 < 1 ^ 2 := by rw [hFsq]; linarith
      nlinarith
    have hF2_lt_F : F ^ 2 < F := by nlinarith
    have hpow2 : (F ^ 2) ^ k' < F ^ k' := pow_lt_pow_left₀ hF2_lt_F (sq_nonneg F) (by omega)
    exact ⟨hP, hpow_lt, hpow2⟩
  refine ⟨hmain, ?_⟩
  have h1 := hmain 1 1 (by norm_num) (by norm_num) (by norm_num)
  have h34 : (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
  have hsq34 : (Real.sqrt (3 / 4)) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have ha : Real.exp (-(1 / 2 : ℝ)) < 3 / 4 := by
    have := h1.2.1
    rw [h34, hsq34] at this
    simpa using this
  have hb : (3 / 4 : ℝ) < Real.sqrt (3 / 4) := by
    have := h1.2.2
    rw [h34, hsq34] at this
    simpa using this
  exact ⟨ha, hb⟩

/-- **Repaired Corollary 1 (Uniform Confidence Regions for Arbitrary Priors, Eqs. 2–3, 5–6,
with corrected radius `δ² ≥ (4 / n) (ln(2 / ε) + 2 ln dim(2n, d²))`)**:
In the exact measure-theoretic setup of pp. 7–10:
- `(Ω, μ)` is a measure space (purified pure states `P(H ⊗ K)` with Haar measure);
- `ℓ b x ≥ 0` are POVM likelihoods with `c b = ∫ x, ℓ b x ∂μ`, `∑ b, c b = 1`, and posterior
  `ν b x = (c b)⁻¹ * ℓ b x`;
- `Q : Ω → ℝ` is any prior probability density (`Q ≥ 0`);
- For each outcome `b`, `Ω_μ b ⊆ Ω_δ b` are measurable subsets and `t_fail b : Ω → ℝ` is the
  `k' = n`-copy covariant failure test (`0 ≤ t_fail b x ≤ 1`) satisfying:
  1. `∀ x ∉ Ω_δ b, 1 - ε'' ≤ t_fail b x` (where `ε'' = symDim n (d^2) * exp(-(δ²/4) * n)`);
  2. `∀ x ∈ Ω_μ b, t_fail b x ≤ ε''`;
  3. De Finetti domination on `2n` copies:
     `∑ b, ∫ x, Q x * ℓ b x * t_fail b x ∂μ ≤ symDim (2 * n) (d^2) * ∑ b, ∫ x, ℓ b x * t_fail b x ∂μ`;
  4. High-probability region criterion Eq. (5):
     `∀ b, ∫ x in (Ω_μ b)ᶜ, ℓ b x ∂μ ≤ c b * ((ε / 2) * (symDim (2 * n) (d^2) : ℝ)⁻¹)`;
  5. Prior normalization under the POVM: `∑ b, ∫ x, Q x * ℓ b x ∂μ = 1`.
Then:
- `P_fail = ∑ b, ∫ x in (Ω_δ b)ᶜ, Q x * ℓ b x ∂μ ≤ ε'' + symDim (2 * n) (d^2) * ε'' + ε / 2`;
- For `1 ≤ n`, `2 ≤ d`, `0 < ε`, and the repaired radius
  `δ² ≥ (4 / n) * (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d^2)))`,
  **`P_fail ≤ ε`**! -/
public theorem confidence_region_corollary1_repaired
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Outcome : Type*} [Fintype Outcome]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {ε δ : ℝ} (hε : 0 < ε)
    (ℓ t_fail : Outcome → Ω → ℝ) (Q : Ω → ℝ)
    (Ω_μ Ω_δ : Outcome → Set Ω)
    (hΩ_μ : ∀ b, MeasurableSet (Ω_μ b))
    (hΩ_δ : ∀ b, MeasurableSet (Ω_δ b))
    (hQ_nn : ∀ x, 0 ≤ Q x) (hℓ_nn : ∀ b x, 0 ≤ ℓ b x)
    (ht_nn : ∀ b x, 0 ≤ t_fail b x) (ht_le1 : ∀ b x, t_fail b x ≤ 1)
    (hQℓ_int : ∀ b, Integrable (fun x => Q x * ℓ b x) μ)
    (hQℓt_int : ∀ b, Integrable (fun x => Q x * ℓ b x * t_fail b x) μ)
    (hℓ_int : ∀ b, Integrable (fun x => ℓ b x) μ)
    (hℓt_int : ∀ b, Integrable (fun x => ℓ b x * t_fail b x) μ)
    (hsum_c : ∑ b : Outcome, ∫ x, ℓ b x ∂μ = 1)
    (hsum_Q : ∑ b : Outcome, ∫ x, Q x * ℓ b x ∂μ = 1)
    (hout : ∀ b, ∀ x ∈ (Ω_δ b)ᶜ,
      1 - (symDim n (d ^ 2) : ℝ) * Real.exp (-(δ ^ 2 / 4) * n) ≤ t_fail b x)
    (hin : ∀ b, ∀ x ∈ Ω_μ b,
      t_fail b x ≤ (symDim n (d ^ 2) : ℝ) * Real.exp (-(δ ^ 2 / 4) * n))
    (hdeFinetti : ∑ b : Outcome, ∫ x, Q x * ℓ b x * t_fail b x ∂μ ≤
      (symDim (2 * n) (d ^ 2) : ℝ) * ∑ b : Outcome, ∫ x, ℓ b x * t_fail b x ∂μ)
    (hregion : ∀ b, ∫ x in (Ω_μ b)ᶜ, ℓ b x ∂μ ≤
      (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹))
    (hδ_radius : (4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2))) ≤ δ ^ 2) :
    let ε'' : ℝ := (symDim n (d ^ 2) : ℝ) * Real.exp (-(δ ^ 2 / 4) * n)
    let P_fail : ℝ := ∑ b : Outcome, ∫ x in (Ω_δ b)ᶜ, Q x * ℓ b x ∂μ
    P_fail ≤ ε'' + (symDim (2 * n) (d ^ 2) : ℝ) * ε'' + ε / 2 ∧
    P_fail ≤ ε := by
  intro ε'' P_fail
  have hd2_ge2 : 2 ≤ d ^ 2 := by nlinarith
  have hD2n_pos : (0 : ℝ) < symDim (2 * n) (d ^ 2) :=
    Nat.cast_pos.mpr (symDim_pos (2 * n) (by omega))
  have hstep1 : P_fail ≤ ε'' + ∑ b : Outcome, ∫ x, Q x * ℓ b x * t_fail b x ∂μ := by
    have hper : ∀ b, ∫ x in (Ω_δ b)ᶜ, Q x * ℓ b x ∂μ ≤
        ε'' * (∫ x, Q x * ℓ b x ∂μ) + ∫ x, Q x * ℓ b x * t_fail b x ∂μ := by
      intro b
      have hle_set : ∫ x in (Ω_δ b)ᶜ, Q x * ℓ b x ∂μ ≤
          ∫ x in (Ω_δ b)ᶜ, (Q x * ℓ b x * t_fail b x + ε'' * (Q x * ℓ b x)) ∂μ := by
        refine setIntegral_mono_on (hQℓ_int b).integrableOn
          ((hQℓt_int b).add ((hQℓ_int b).const_mul ε'')).integrableOn (hΩ_δ b).compl fun x hx => ?_
        have h1 : 1 ≤ t_fail b x + ε'' := by linarith [hout b x hx]
        have hnn : 0 ≤ Q x * ℓ b x := mul_nonneg (hQ_nn x) (hℓ_nn b x)
        nlinarith
      have hsplit : ∫ x in (Ω_δ b)ᶜ, (Q x * ℓ b x * t_fail b x + ε'' * (Q x * ℓ b x)) ∂μ =
          (∫ x in (Ω_δ b)ᶜ, Q x * ℓ b x * t_fail b x ∂μ) +
          ε'' * ∫ x in (Ω_δ b)ᶜ, Q x * ℓ b x ∂μ := by
        rw [integral_add (hQℓt_int b).integrableOn ((hQℓ_int b).const_mul ε'').integrableOn,
            integral_const_mul]
      have hfull1 : ∫ x in (Ω_δ b)ᶜ, Q x * ℓ b x * t_fail b x ∂μ ≤
          ∫ x, Q x * ℓ b x * t_fail b x ∂μ :=
        setIntegral_le_integral (hQℓt_int b)
          (ae_of_all μ fun x => mul_nonneg (mul_nonneg (hQ_nn x) (hℓ_nn b x)) (ht_nn b x))
      have hfull2 : ∫ x in (Ω_δ b)ᶜ, Q x * ℓ b x ∂μ ≤ ∫ x, Q x * ℓ b x ∂μ :=
        setIntegral_le_integral (hQℓ_int b)
          (ae_of_all μ fun x => mul_nonneg (hQ_nn x) (hℓ_nn b x))
      have hε''_nn : 0 ≤ ε'' := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_left hfull2 hε''_nn]
    calc P_fail
        ≤ ∑ b : Outcome, (ε'' * (∫ x, Q x * ℓ b x ∂μ) + ∫ x, Q x * ℓ b x * t_fail b x ∂μ) :=
          Finset.sum_le_sum fun b _ => hper b
      _ = ε'' * (∑ b : Outcome, ∫ x, Q x * ℓ b x ∂μ) +
            ∑ b : Outcome, ∫ x, Q x * ℓ b x * t_fail b x ∂μ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ε'' + ∑ b : Outcome, ∫ x, Q x * ℓ b x * t_fail b x ∂μ := by rw [hsum_Q, mul_one]
  have hstep2 : ∑ b : Outcome, ∫ x, ℓ b x * t_fail b x ∂μ ≤
      ε'' + (ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹ := by
    have hper : ∀ b, ∫ x, ℓ b x * t_fail b x ∂μ ≤
        ε'' * (∫ x, ℓ b x ∂μ) + (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) := by
      intro b
      have hdecomp : ∫ x, ℓ b x * t_fail b x ∂μ =
          (∫ x in Ω_μ b, ℓ b x * t_fail b x ∂μ) + ∫ x in (Ω_μ b)ᶜ, ℓ b x * t_fail b x ∂μ :=
        (integral_add_compl (hΩ_μ b) (hℓt_int b)).symm
      have hpart1 : ∫ x in Ω_μ b, ℓ b x * t_fail b x ∂μ ≤ ε'' * ∫ x, ℓ b x ∂μ := by
        calc ∫ x in Ω_μ b, ℓ b x * t_fail b x ∂μ
            ≤ ∫ x in Ω_μ b, ε'' * ℓ b x ∂μ := by
              refine setIntegral_mono_on (hℓt_int b).integrableOn
                ((hℓ_int b).const_mul ε'').integrableOn (hΩ_μ b) fun x hx => ?_
              have := hin b x hx
              nlinarith [hℓ_nn b x]
          _ = ε'' * ∫ x in Ω_μ b, ℓ b x ∂μ := integral_const_mul _ _
          _ ≤ ε'' * ∫ x, ℓ b x ∂μ := by
              refine mul_le_mul_of_nonneg_left
                (setIntegral_le_integral (hℓ_int b) (ae_of_all μ fun x => hℓ_nn b x))
                (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      have hpart2 : ∫ x in (Ω_μ b)ᶜ, ℓ b x * t_fail b x ∂μ ≤
          (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) := by
        calc ∫ x in (Ω_μ b)ᶜ, ℓ b x * t_fail b x ∂μ
            ≤ ∫ x in (Ω_μ b)ᶜ, ℓ b x ∂μ := by
              refine setIntegral_mono_on (hℓt_int b).integrableOn
                (hℓ_int b).integrableOn (hΩ_μ b).compl fun x _ => ?_
              nlinarith [hℓ_nn b x, ht_le1 b x]
          _ ≤ (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) := hregion b
      linarith
    calc ∑ b : Outcome, ∫ x, ℓ b x * t_fail b x ∂μ
        ≤ ∑ b : Outcome,
            (ε'' * (∫ x, ℓ b x ∂μ) +
              (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹)) :=
          Finset.sum_le_sum fun b _ => hper b
      _ = ε'' * (∑ b : Outcome, ∫ x, ℓ b x ∂μ) +
            (∑ b : Outcome, ∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = ε'' + (ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹ := by rw [hsum_c, mul_one, one_mul]
  have hbound1 : P_fail ≤ ε'' + (symDim (2 * n) (d ^ 2) : ℝ) * ε'' + ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hstep2 hD2n_pos.le
    have hcancel : (symDim (2 * n) (d ^ 2) : ℝ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) =
        ε / 2 := by
      field_simp [hD2n_pos.ne']
    linarith [hstep1, hdeFinetti, hmul, hcancel]
  refine ⟨hbound1, ?_⟩
  have hcomb : (1 + (symDim (2 * n) (d ^ 2) : ℝ)) * (symDim n (d ^ 2) : ℝ) ≤
      (symDim (2 * n) (d ^ 2) : ℝ) ^ 2 := by
    exact_mod_cast (symDim_double_dom hn hd2_ge2).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp_le : (symDim (2 * n) (d ^ 2) : ℝ) ^ 2 * Real.exp (-(δ ^ 2 / 4) * n) ≤ ε / 2 := by
    have h1 : Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)) ≤ (δ ^ 2 / 4) * n := by
      have hmul := mul_le_mul_of_nonneg_left hδ_radius (by positivity : (0 : ℝ) ≤ (n : ℝ) / 4)
      have hlhs : ((n : ℝ) / 4) * ((4 / (n : ℝ)) *
          (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)))) =
          Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)) := by
        field_simp [hn_pos.ne']
      linarith
    have hneg : -(δ ^ 2 / 4) * n ≤ -(Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2))) := by
      linarith
    have hexp_mono := Real.exp_le_exp.mpr hneg
    have hrhs_eval : Real.exp (-(Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)))) =
        (ε / 2) * ((symDim (2 * n) (d ^ 2) : ℝ) ^ 2)⁻¹ := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
          show (2 : ℝ) * Real.log (symDim (2 * n) (d ^ 2)) =
            Real.log ((symDim (2 * n) (d ^ 2) : ℝ) ^ 2) by
            rw [Real.log_pow]; ring,
          Real.exp_log (by positivity)]
      field_simp [hε.ne', hD2n_pos.ne']
    rw [hrhs_eval] at hexp_mono
    calc (symDim (2 * n) (d ^ 2) : ℝ) ^ 2 * Real.exp (-(δ ^ 2 / 4) * n)
        ≤ (symDim (2 * n) (d ^ 2) : ℝ) ^ 2 * ((ε / 2) * ((symDim (2 * n) (d ^ 2) : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hexp_mono (sq_nonneg _)
      _ = ε / 2 := by field_simp [hD2n_pos.ne']
  have hfirst : ε'' + (symDim (2 * n) (d ^ 2) : ℝ) * ε'' ≤ ε / 2 := by
    have hfact : ε'' + (symDim (2 * n) (d ^ 2) : ℝ) * ε'' =
        ((1 + (symDim (2 * n) (d ^ 2) : ℝ)) * (symDim n (d ^ 2) : ℝ)) *
          Real.exp (-(δ ^ 2 / 4) * n) := by
      dsimp only [ε'']; ring
    rw [hfact]
    exact (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le).trans hexp_le
  linarith

/-- **Repaired Corollary 1 (Pointwise / Adversarial Single-State Coverage, p. 4 & p. 10 line 741)**:
Specializing to a Dirac delta at ANY fixed (even adversarially chosen) state `x₀ ∈ Ω`,
the confidence region `Ω_δ b` contains `x₀` with probability at least `1 - ε`:
`∑ b, (if x₀ ∈ Ω_δ b then ℓ b x₀ else 0) ≥ 1 - ε`. -/
public theorem confidence_region_corollary1_pointwise
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Outcome : Type*} [Fintype Outcome]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {ε δ : ℝ} (hε : 0 < ε)
    (ℓ t_fail : Outcome → Ω → ℝ) (x₀ : Ω)
    (Ω_μ Ω_δ : Outcome → Set Ω) [∀ b, Decidable (x₀ ∈ Ω_δ b)]
    (hΩ_μ : ∀ b, MeasurableSet (Ω_μ b))
    (hℓ_nn : ∀ b x, 0 ≤ ℓ b x)
    (ht_nn : ∀ b x, 0 ≤ t_fail b x) (ht_le1 : ∀ b x, t_fail b x ≤ 1)
    (hℓ_int : ∀ b, Integrable (fun x => ℓ b x) μ)
    (hℓt_int : ∀ b, Integrable (fun x => ℓ b x * t_fail b x) μ)
    (hsum_c : ∑ b : Outcome, ∫ x, ℓ b x ∂μ = 1)
    (hsum_x₀ : ∑ b : Outcome, ℓ b x₀ = 1)
    (hout : ∀ b, x₀ ∉ Ω_δ b →
      1 - (symDim n (d ^ 2) : ℝ) * Real.exp (-(δ ^ 2 / 4) * n) ≤ t_fail b x₀)
    (hin : ∀ b, ∀ x ∈ Ω_μ b,
      t_fail b x ≤ (symDim n (d ^ 2) : ℝ) * Real.exp (-(δ ^ 2 / 4) * n))
    (hdeFinetti : ∑ b : Outcome, ℓ b x₀ * t_fail b x₀ ≤
      (symDim (2 * n) (d ^ 2) : ℝ) * ∑ b : Outcome, ∫ x, ℓ b x * t_fail b x ∂μ)
    (hregion : ∀ b, ∫ x in (Ω_μ b)ᶜ, ℓ b x ∂μ ≤
      (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹))
    (hδ_radius : (4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2))) ≤ δ ^ 2) :
    1 - ε ≤ ∑ b : Outcome, if x₀ ∈ Ω_δ b then ℓ b x₀ else 0 := by
  let ε'' : ℝ := (symDim n (d ^ 2) : ℝ) * Real.exp (-(δ ^ 2 / 4) * n)
  have hd2_ge2 : 2 ≤ d ^ 2 := by nlinarith
  have hD2n_pos : (0 : ℝ) < symDim (2 * n) (d ^ 2) :=
    Nat.cast_pos.mpr (symDim_pos (2 * n) (by omega))
  have hPfail_le : ∑ b : Outcome, (if x₀ ∈ Ω_δ b then 0 else ℓ b x₀) ≤
      ε'' + ∑ b : Outcome, ℓ b x₀ * t_fail b x₀ := by
    have hper : ∀ b, (if x₀ ∈ Ω_δ b then 0 else ℓ b x₀) ≤
        ε'' * ℓ b x₀ + ℓ b x₀ * t_fail b x₀ := by
      intro b
      by_cases hx : x₀ ∈ Ω_δ b
      · rw [ite_eq_left hx]
        have hε''_nn : 0 ≤ ε'' := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
        nlinarith [hℓ_nn b x₀, ht_nn b x₀]
      · rw [ite_eq_right hx]
        have h1 : 1 ≤ t_fail b x₀ + ε'' := by linarith [hout b hx]
        nlinarith [hℓ_nn b x₀]
    calc ∑ b : Outcome, (if x₀ ∈ Ω_δ b then 0 else ℓ b x₀)
        ≤ ∑ b : Outcome, (ε'' * ℓ b x₀ + ℓ b x₀ * t_fail b x₀) :=
          Finset.sum_le_sum fun b _ => hper b
      _ = ε'' * (∑ b : Outcome, ℓ b x₀) + ∑ b : Outcome, ℓ b x₀ * t_fail b x₀ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ε'' + ∑ b : Outcome, ℓ b x₀ * t_fail b x₀ := by rw [hsum_x₀, mul_one]
  have hstep2 : ∑ b : Outcome, ∫ x, ℓ b x * t_fail b x ∂μ ≤
      ε'' + (ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹ := by
    have hper : ∀ b, ∫ x, ℓ b x * t_fail b x ∂μ ≤
        ε'' * (∫ x, ℓ b x ∂μ) + (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) := by
      intro b
      have hdecomp : ∫ x, ℓ b x * t_fail b x ∂μ =
          (∫ x in Ω_μ b, ℓ b x * t_fail b x ∂μ) + ∫ x in (Ω_μ b)ᶜ, ℓ b x * t_fail b x ∂μ :=
        (integral_add_compl (hΩ_μ b) (hℓt_int b)).symm
      have hpart1 : ∫ x in Ω_μ b, ℓ b x * t_fail b x ∂μ ≤ ε'' * ∫ x, ℓ b x ∂μ := by
        calc ∫ x in Ω_μ b, ℓ b x * t_fail b x ∂μ
            ≤ ∫ x in Ω_μ b, ε'' * ℓ b x ∂μ := by
              refine setIntegral_mono_on (hℓt_int b).integrableOn
                ((hℓ_int b).const_mul ε'').integrableOn (hΩ_μ b) fun x hx => ?_
              have := hin b x hx
              nlinarith [hℓ_nn b x]
          _ = ε'' * ∫ x in Ω_μ b, ℓ b x ∂μ := integral_const_mul _ _
          _ ≤ ε'' * ∫ x, ℓ b x ∂μ := by
              refine mul_le_mul_of_nonneg_left
                (setIntegral_le_integral (hℓ_int b) (ae_of_all μ fun x => hℓ_nn b x))
                (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      have hpart2 : ∫ x in (Ω_μ b)ᶜ, ℓ b x * t_fail b x ∂μ ≤
          (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) := by
        calc ∫ x in (Ω_μ b)ᶜ, ℓ b x * t_fail b x ∂μ
            ≤ ∫ x in (Ω_μ b)ᶜ, ℓ b x ∂μ := by
              refine setIntegral_mono_on (hℓt_int b).integrableOn
                (hℓ_int b).integrableOn (hΩ_μ b).compl fun x _ => ?_
              nlinarith [hℓ_nn b x, ht_le1 b x]
          _ ≤ (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) := hregion b
      linarith
    calc ∑ b : Outcome, ∫ x, ℓ b x * t_fail b x ∂μ
        ≤ ∑ b : Outcome,
            (ε'' * (∫ x, ℓ b x ∂μ) +
              (∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹)) :=
          Finset.sum_le_sum fun b _ => hper b
      _ = ε'' * (∑ b : Outcome, ∫ x, ℓ b x ∂μ) +
            (∑ b : Outcome, ∫ x, ℓ b x ∂μ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = ε'' + (ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹ := by rw [hsum_c, mul_one, one_mul]
  have hmul := mul_le_mul_of_nonneg_left hstep2 hD2n_pos.le
  have hcancel : (symDim (2 * n) (d ^ 2) : ℝ) * ((ε / 2) * (symDim (2 * n) (d ^ 2) : ℝ)⁻¹) =
      ε / 2 := by field_simp [hD2n_pos.ne']
  have hcomb : (1 + (symDim (2 * n) (d ^ 2) : ℝ)) * (symDim n (d ^ 2) : ℝ) ≤
      (symDim (2 * n) (d ^ 2) : ℝ) ^ 2 := by
    exact_mod_cast (symDim_double_dom hn hd2_ge2).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp_le : (symDim (2 * n) (d ^ 2) : ℝ) ^ 2 * Real.exp (-(δ ^ 2 / 4) * n) ≤ ε / 2 := by
    have h1 : Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)) ≤ (δ ^ 2 / 4) * n := by
      have hm := mul_le_mul_of_nonneg_left hδ_radius (by positivity : (0 : ℝ) ≤ (n : ℝ) / 4)
      have hlhs : ((n : ℝ) / 4) * ((4 / (n : ℝ)) *
          (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)))) =
          Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)) := by
        field_simp [hn_pos.ne']
      linarith
    have hexp_mono := Real.exp_le_exp.mpr (show -(δ ^ 2 / 4) * n ≤
        -(Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2))) by linarith)
    have hrhs_eval : Real.exp (-(Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)))) =
        (ε / 2) * ((symDim (2 * n) (d ^ 2) : ℝ) ^ 2)⁻¹ := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
          show (2 : ℝ) * Real.log (symDim (2 * n) (d ^ 2)) =
            Real.log ((symDim (2 * n) (d ^ 2) : ℝ) ^ 2) by
            rw [Real.log_pow]; ring,
          Real.exp_log (by positivity)]
      field_simp [hε.ne', hD2n_pos.ne']
    rw [hrhs_eval] at hexp_mono
    calc (symDim (2 * n) (d ^ 2) : ℝ) ^ 2 * Real.exp (-(δ ^ 2 / 4) * n)
        ≤ (symDim (2 * n) (d ^ 2) : ℝ) ^ 2 * ((ε / 2) * ((symDim (2 * n) (d ^ 2) : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hexp_mono (sq_nonneg _)
      _ = ε / 2 := by field_simp [hD2n_pos.ne']
  have hfail_le_ε : ∑ b : Outcome, (if x₀ ∈ Ω_δ b then 0 else ℓ b x₀) ≤ ε := by
    have hfact : ε'' + (symDim (2 * n) (d ^ 2) : ℝ) * ε'' =
        ((1 + (symDim (2 * n) (d ^ 2) : ℝ)) * (symDim n (d ^ 2) : ℝ)) *
          Real.exp (-(δ ^ 2 / 4) * n) := by
      dsimp only [ε'']; ring
    have hfirst : ε'' + (symDim (2 * n) (d ^ 2) : ℝ) * ε'' ≤ ε / 2 := by
      rw [hfact]
      exact (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le).trans hexp_le
    linarith [hPfail_le, hdeFinetti, hmul, hcancel]
  have hcomp : (∑ b : Outcome, if x₀ ∈ Ω_δ b then ℓ b x₀ else 0) +
      (∑ b : Outcome, if x₀ ∈ Ω_δ b then 0 else ℓ b x₀) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum_x₀]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hx : x₀ ∈ Ω_δ b <;> simp [hx]
  linarith

/-! ## Part 4: Independent Measurements, MLE Equivalence, Pinsker Inequality & Asymptotics
(Letter pp. 4–5, Supplemental Sec. 2 pp. 10–11 Eqs. 7–9, Apps. A & C–D) -/

/-- **Sec. 2, Eq. (7) Maximum-Likelihood Equivalence**:
For independent POVM measurements with outcome counts `f : Fin r → ℕ` (`∑ f = n > 0`) and
relative frequencies `fbar i = (f i : ℝ) / n`, comparing product likelihoods
`∏ i, (p₁ i)^(f i)` is equivalent to comparing the normalized log-likelihood
`∑ i, fbar i * Real.log (p i)`. -/
public theorem independent_measurement_mle_equiv_eq7 {r n : ℕ} (hn : 0 < n)
    (f : Fin r → ℕ) (p₁ p₂ : Fin r → ℝ) (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ i, 0 < p₂ i) :
    (∏ i : Fin r, (p₂ i) ^ (f i)) ≤ (∏ i : Fin r, (p₁ i) ^ (f i)) ↔
      (∑ i : Fin r, ((f i : ℝ) / n) * Real.log (p₂ i)) ≤
        (∑ i : Fin r, ((f i : ℝ) / n) * Real.log (p₁ i)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_pos : ∀ p : Fin r → ℝ, (∀ i, 0 < p i) → 0 < ∏ i : Fin r, (p i) ^ (f i) :=
    fun p hp => Finset.prod_pos fun i _ => pow_pos (hp i) _
  have hlog : ∀ p : Fin r → ℝ, (∀ i, 0 < p i) →
      Real.log (∏ i : Fin r, (p i) ^ (f i)) / n =
        ∑ i : Fin r, ((f i : ℝ) / n) * Real.log (p i) := by
    intro p hp
    rw [Real.log_prod (fun i _ => (pow_pos (hp i) _).ne'), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow]
    ring
  rw [← hlog p₁ hp₁, ← hlog p₂ hp₂, div_le_div_iff_of_pos_right hn_pos,
      Real.log_le_log_iff (hprod_pos p₂ hp₂) (hprod_pos p₁ hp₁)]

/-- Discrete Kullback-Leibler divergence `D(p ‖ q) = ∑_i p_i ln(p_i / q_i)` (with `0 ln 0 = 0`,
Sec. 2, p. 11). -/
public noncomputable def klDiv {r : ℕ} (p q : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, if p i = 0 then 0 else p i * Real.log (p i / q i)

/-- **Gibbs' Inequality & Eq. (9) Unique Global Minimizer**:
For probability distributions `p, q : Fin r → ℝ` (`p i ≥ 0`, `q i > 0`, `∑ p = ∑ q = 1`),
`0 ≤ klDiv p q`, and `klDiv p q = 0 ↔ p = q`. In particular, `f̄ = E(σ)` (Eq. 9) is the unique
global minimizer of the decay exponent `- ∑ f̄_i ln(tr E_i σ)` (Eq. 8). -/
public theorem klDiv_nonneg_and_eq_zero_iff {r : ℕ} (p q : Fin r → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin r, p i = 1) (hsq : ∑ i : Fin r, q i = 1) :
    0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ p = q) := by
  have hterm : ∀ i : Fin r, p i - q i ≤ if p i = 0 then 0 else p i * Real.log (p i / q i) := by
    intro i
    by_cases h0 : p i = 0
    · rw [ite_eq_left h0, h0, zero_sub]
      linarith [hq i]
    · rw [ite_eq_right h0]
      have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm h0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq i) hpi)
      have hneg : -Real.log (p i / q i) = Real.log (q i / p i) := by
        rw [← Real.log_inv, inv_div]
      have hmul := mul_le_mul_of_nonneg_left hlog hpi.le
      have hsimp : p i * (q i / p i - 1) = q i - p i := by field_simp [hpi.ne']
      rw [hsimp, ← hneg] at hmul
      linarith
  have hnn : 0 ≤ klDiv p q := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib, hsp, hsq, sub_self] at hsum
    exact hsum
  refine ⟨hnn, ⟨fun h0 => ?_, fun heq => ?_⟩⟩
  · ext i
    have hdiff_nn : ∀ j : Fin r,
        0 ≤ (if p j = 0 then 0 else p j * Real.log (p j / q j)) - (p j - q j) :=
      fun j => sub_nonneg.mpr (hterm j)
    have hsum0 : ∑ j : Fin r,
        ((if p j = 0 then 0 else p j * Real.log (p j / q j)) - (p j - q j)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsp, hsq, sub_self, sub_zero]
      exact h0
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hdiff_nn j).mp hsum0 i (Finset.mem_univ i)
    by_cases hp0 : p i = 0
    · rw [ite_eq_left hp0, hp0] at hi
      linarith [hq i]
    · rw [ite_eq_right hp0] at hi
      have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
      have hlog_eq : Real.log (q i / p i) = q i / p i - 1 := by
        have hneg : -Real.log (p i / q i) = Real.log (q i / p i) := by
          rw [← Real.log_inv, inv_div]
        have h1 : p i * Real.log (p i / q i) = p i - q i := by linarith
        have h2 : p i * Real.log (q i / p i) = q i - p i := by rw [← hneg]; linarith
        have h3 : q i - p i = p i * (q i / p i - 1) := by field_simp [hpi.ne']
        exact mul_left_cancel₀ hpi.ne' (h2.trans h3)
      by_contra hne
      have hrat_ne : q i / p i ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq hpi.ne').mp h1).symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos (hq i) hpi) hrat_ne
      linarith
  · subst heq
    unfold klDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : p i = 0
    · simp [h0]
    · simp [h0]

/-- Binary Pinsker inequality helper: for `a ∈ [0, 1]` and `b ∈ (0, 1)`,
`2 * (a - b) ^ 2 ≤ (if a = 0 then 0 else a * log (a / b)) + (if a = 1 then 0 else (1 - a) * log ((1 - a) / (1 - b)))`. -/
private theorem binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤
      (if a = 0 then 0 else a * Real.log (a / b)) +
      (if a = 1 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
  by_cases ha_eq0 : a = 0
  · subst ha_eq0
    simp only [↓reduceIte, zero_ne_one, zero_sub, sub_zero, zero_add, neg_sq]
    let g : ℝ → ℝ := fun x => -Real.log (1 - x) - 2 * x ^ 2
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (by fun_prop)
        refine ContinuousOn.neg ?_
        refine ContinuousOn.log (by fun_prop) fun x hx => ?_
        linarith [hx.2]
      · refine DifferentiableOn.sub ?_ (by fun_prop)
        refine DifferentiableOn.neg ?_
        refine DifferentiableOn.log (by fun_prop) fun x hx => ?_
        rw [interior_Ico] at hx
        linarith [hx.2]
      · intro x hx
        rw [interior_Ico] at hx
        have h1mx : 0 < 1 - x := by linarith [hx.2]
        have hd : HasDerivAt g ((1 - x)⁻¹ - 4 * x) x := by
          have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
          have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
            h1.log h1mx.ne'
          have h3 : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (-((-1) / (1 - x))) x := h2.neg
          have h4 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (2 * (2 * x ^ (2 - 1))) x :=
            (hasDerivAt_pow 2 x).const_mul 2
          convert h3.sub h4 using 1
          field_simp [h1mx.ne']
          ring
        rw [hd.deriv]
        have hnn : 0 ≤ (1 - 2 * x) ^ 2 / (1 - x) := div_nonneg (sq_nonneg _) h1mx.le
        have heq : (1 - x)⁻¹ - 4 * x = (1 - 2 * x) ^ 2 / (1 - x) := by
          field_simp [h1mx.ne']; ring
        linarith
    have hgb : g 0 ≤ g b := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hb0.le, hb1⟩ hb0.le
    rw [hg0] at hgb
    have hlog : Real.log (1 / (1 - b)) = -Real.log (1 - b) := by
      rw [one_div, Real.log_inv]
    dsimp only [g] at hgb
    linarith
  · by_cases ha_eq1 : a = 1
    · subst ha_eq1
      simp only [one_ne_zero, ↓reduceIte, add_zero, one_mul]
      let g : ℝ → ℝ := fun x => -Real.log (1 - x) - 2 * x ^ 2
      have h1mb0 : 0 < 1 - b := by linarith
      have h1mb1 : 1 - b < 1 := by linarith
      have hg0 : g 0 = 0 := by simp [g]
      have hmono : MonotoneOn g (Set.Ico 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
        · refine ContinuousOn.sub ?_ (by fun_prop)
          refine ContinuousOn.neg ?_
          refine ContinuousOn.log (by fun_prop) fun x hx => ?_
          linarith [hx.2]
        · refine DifferentiableOn.sub ?_ (by fun_prop)
          refine DifferentiableOn.neg ?_
          refine DifferentiableOn.log (by fun_prop) fun x hx => ?_
          rw [interior_Ico] at hx
          linarith [hx.2]
        · intro x hx
          rw [interior_Ico] at hx
          have h1mx : 0 < 1 - x := by linarith [hx.2]
          have hd : HasDerivAt g ((1 - x)⁻¹ - 4 * x) x := by
            have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
            have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
              h1.log h1mx.ne'
            have h3 : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (-((-1) / (1 - x))) x := h2.neg
            have h4 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (2 * (2 * x ^ (2 - 1))) x :=
              (hasDerivAt_pow 2 x).const_mul 2
            convert h3.sub h4 using 1
            field_simp [h1mx.ne']; ring
          rw [hd.deriv]
          have hnn : 0 ≤ (1 - 2 * x) ^ 2 / (1 - x) := div_nonneg (sq_nonneg _) h1mx.le
          have heq : (1 - x)⁻¹ - 4 * x = (1 - 2 * x) ^ 2 / (1 - x) := by
            field_simp [h1mx.ne']; ring
          linarith
      have hgb : g 0 ≤ g (1 - b) := hmono ⟨le_rfl, zero_lt_one⟩ ⟨h1mb0.le, h1mb1⟩ h1mb0.le
      rw [hg0] at hgb
      dsimp only [g] at hgb
      have hlog : Real.log (1 / b) = -Real.log b := by rw [one_div, Real.log_inv]
      have h1 : 1 - (1 - b) = b := by ring
      rw [h1] at hgb
      linarith
    · simp only [ite_eq_right ha_eq0, ite_eq_right ha_eq1]
      have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_eq1
      let g : ℝ → ℝ := fun x =>
        a * (Real.log a - Real.log x) + (1 - a) * (Real.log (1 - a) - Real.log (1 - x)) -
          2 * (a - x) ^ 2
      have hga : g a = 0 := by simp [g]
      have hderiv : ∀ x, 0 < x → x < 1 →
          HasDerivAt g ((x - a) * (1 - 2 * x) ^ 2 / (x * (1 - x))) x := by
        intro x hx0 hx1
        have h1mx : 0 < 1 - x := by linarith
        have hd1 : HasDerivAt (fun y => a * (Real.log a - Real.log y)) (a * (-x⁻¹)) x :=
          ((Real.hasDerivAt_log hx0.ne').const_sub (Real.log a)).const_mul a
        have hd2 : HasDerivAt (fun y => (1 - a) * (Real.log (1 - a) - Real.log (1 - y)))
            ((1 - a) * (1 - x)⁻¹) x := by
          have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
          have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
            hsub.log h1mx.ne'
          have hdiff := (hlog.const_sub (Real.log (1 - a))).const_mul (1 - a)
          convert hdiff using 1
          field_simp [h1mx.ne']
        have hd3 : HasDerivAt (fun y => 2 * (a - y) ^ 2) (-4 * (a - x)) x := by
          have hsub : HasDerivAt (fun y : ℝ => a - y) (-1) x := (hasDerivAt_id x).const_sub a
          have hsq : HasDerivAt (fun y : ℝ => (a - y) ^ 2) (2 * (a - x) ^ (2 - 1) * (-1)) x :=
            hsub.pow 2
          convert hsq.const_mul 2 using 1
          ring
        convert (hd1.add hd2).sub hd3 using 1
        field_simp [hx0.ne', h1mx.ne']
        ring
      have hge0 : 0 ≤ g b := by
        rcases le_total b a with hba | hab
        · have hanti : AntitoneOn g (Set.Ioc 0 a) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 a) ?_ ?_ ?_
            · intro x hx
              exact (hderiv x hx.1 (lt_of_le_of_lt hx.2 ha_lt1)).continuousAt.continuousWithinAt
            · intro x hx
              rw [interior_Ioc] at hx
              exact (hderiv x hx.1 (lt_trans hx.2 ha_lt1)).differentiableAt.differentiableWithinAt
            · intro x hx
              rw [interior_Ioc] at hx
              rw [(hderiv x hx.1 (lt_trans hx.2 ha_lt1)).deriv]
              have hnum : (x - a) * (1 - 2 * x) ^ 2 ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (sq_nonneg _)
              have hden : 0 < x * (1 - x) :=
                mul_pos hx.1 (by linarith [hx.2, ha_lt1])
              exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
          have := hanti ⟨hb0, hba⟩ ⟨ha_pos, le_rfl⟩ hba
          linarith [hga]
        · have hmono : MonotoneOn g (Set.Ico a 1) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ico a 1) ?_ ?_ ?_
            · intro x hx
              exact (hderiv x (lt_of_lt_of_le ha_pos hx.1) hx.2).continuousAt.continuousWithinAt
            · intro x hx
              rw [interior_Ico] at hx
              exact (hderiv x (lt_trans ha_pos hx.1) hx.2).differentiableAt.differentiableWithinAt
            · intro x hx
              rw [interior_Ico] at hx
              rw [(hderiv x (lt_trans ha_pos hx.1) hx.2).deriv]
              have hnum : 0 ≤ (x - a) * (1 - 2 * x) ^ 2 :=
                mul_nonneg (by linarith [hx.1]) (sq_nonneg _)
              have hden : 0 < x * (1 - x) :=
                mul_pos (lt_trans ha_pos hx.1) (by linarith [hx.2])
              exact div_nonneg hnum hden.le
          have := hmono ⟨le_rfl, ha_lt1⟩ ⟨hab, hb1⟩ hab
          linarith [hga]
      have hgb : g b = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) -
          2 * (a - b) ^ 2 := by
        dsimp only [g]
        rw [Real.log_div ha_pos.ne' hb0.ne',
            Real.log_div (by linarith : 1 - a ≠ 0) (by linarith : 1 - b ≠ 0)]
      linarith

/-- Log-sum inequality helper on a finset `s`:
`(∑ i ∈ s, p i) * log ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤ ∑ i ∈ s, p i * log (p i / q i)`. -/
private theorem log_sum_ineq {r : ℕ} (s : Finset (Fin r)) (p q : Fin r → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i)
    (hQ : 0 < ∑ i ∈ s, q i) :
    (if ∑ i ∈ s, p i = 0 then 0
      else (∑ i ∈ s, p i) * Real.log ((∑ i ∈ s, p i) / (∑ i ∈ s, q i))) ≤
    ∑ i ∈ s, if p i = 0 then 0 else p i * Real.log (p i / q i) := by
  set P := ∑ i ∈ s, p i
  set Q := ∑ i ∈ s, q i
  by_cases hP0 : P = 0
  · rw [ite_eq_left hP0]
    have hall0 : ∀ i ∈ s, p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi => hp i hi).mp hP0
    have hsum0 : ∑ i ∈ s, (if p i = 0 then (0 : ℝ) else p i * Real.log (p i / q i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hall0 i hi]
    linarith
  · rw [ite_eq_right hP0]
    have hP_pos : 0 < P := lt_of_le_of_ne (Finset.sum_nonneg fun i hi => hp i hi) (Ne.symm hP0)
    have hper : ∀ i ∈ s,
        p i * Real.log (P / Q) + (p i - (P / Q) * q i) ≤
        (if p i = 0 then 0 else p i * Real.log (p i / q i)) := by
      intro i hi
      by_cases hpi0 : p i = 0
      · rw [ite_eq_left hpi0, hpi0, zero_mul, zero_add, zero_sub]
        have : 0 ≤ (P / Q) * q i := mul_nonneg (div_nonneg hP_pos.le hQ.le) (hq i hi).le
        linarith
      · rw [ite_eq_right hpi0]
        have hpi : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm hpi0)
        have hqi : 0 < q i := hq i hi
        have hratio_pos : 0 < (P * q i) / (Q * p i) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hlog_rew : Real.log ((P * q i) / (Q * p i)) =
            Real.log (P / Q) - Real.log (p i / q i) := by
          rw [Real.log_div (mul_pos hP_pos hqi).ne' (mul_pos hQ hpi).ne',
              Real.log_mul hP_pos.ne' hqi.ne',
              Real.log_mul hQ.ne' hpi.ne',
              Real.log_div hP_pos.ne' hQ.ne',
              Real.log_div hpi.ne' hqi.ne']
          ring
        rw [hlog_rew] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpi.le
        have hsimp : p i * ((P * q i) / (Q * p i) - 1) = (P / Q) * q i - p i := by
          field_simp [hpi.ne', hQ.ne']
        rw [hsimp] at hmul
        linarith
    have hsum := Finset.sum_le_sum hper
    have hlhs : ∑ i ∈ s, (p i * Real.log (P / Q) + (p i - (P / Q) * q i)) = P * Real.log (P / Q) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      change P * Real.log (P / Q) + (P - P / Q * Q) = P * Real.log (P / Q)
      field_simp [hQ.ne']
      ring
    linarith

/-- **Sec. 2, p. 11 Discrete Pinsker Inequality**:
For any two probability distributions `p, q : Fin r → ℝ` (`p i ≥ 0`, `q i > 0`, `∑ p = ∑ q = 1`),
`(1 / 2) * (∑ i, |p i - q i|) ^ 2 ≤ klDiv p q`. -/
public theorem pinsker_inequality_discrete {r : ℕ} (p q : Fin r → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin r, p i = 1) (hsq : ∑ i : Fin r, q i = 1) :
    (1 / 2 : ℝ) * (∑ i : Fin r, |p i - q i|) ^ 2 ≤ klDiv p q := by
  let A : Finset (Fin r) := Finset.univ.filter fun i => q i ≤ p i
  let B : Finset (Fin r) := Finset.univ.filter fun i => ¬ q i ≤ p i
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hAB_union : A ∪ B = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hP_split : (∑ i ∈ A, p i) + (∑ i ∈ B, p i) = 1 := by
    rw [← Finset.sum_union hAB_disj, hAB_union, hsp]
  have hQ_split : (∑ i ∈ A, q i) + (∑ i ∈ B, q i) = 1 := by
    rw [← Finset.sum_union hAB_disj, hAB_union, hsq]
  have hKL_split : klDiv p q =
      (∑ i ∈ A, if p i = 0 then 0 else p i * Real.log (p i / q i)) +
      (∑ i ∈ B, if p i = 0 then 0 else p i * Real.log (p i / q i)) := by
    unfold klDiv
    rw [← Finset.sum_union hAB_disj, hAB_union]
  have hL1 : ∑ i : Fin r, |p i - q i| = 2 * ((∑ i ∈ A, p i) - (∑ i ∈ A, q i)) := by
    rw [← hAB_union, Finset.sum_union hAB_disj]
    have h1 : ∑ i ∈ A, |p i - q i| = (∑ i ∈ A, p i) - ∑ i ∈ A, q i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : q i ≤ p i := (Finset.mem_filter.mp hi).2
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    have h2 : ∑ i ∈ B, |p i - q i| = (∑ i ∈ B, q i) - ∑ i ∈ B, p i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : p i < q i := not_le.mp (Finset.mem_filter.mp hi).2
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [h1, h2]
    linarith [hP_split, hQ_split]
  by_cases hA_empty : A = ∅
  · have hsum_A_p : ∑ i ∈ A, p i = 0 := by simp [hA_empty]
    have hsum_A_q : ∑ i ∈ A, q i = 0 := by simp [hA_empty]
    rw [hL1, hsum_A_p, hsum_A_q]
    norm_num
    exact (klDiv_nonneg_and_eq_zero_iff p q hp hq hsp hsq).1
  · by_cases hB_empty : B = ∅
    · have hsum_B_p : ∑ i ∈ B, p i = 0 := by simp [hB_empty]
      have hsum_B_q : ∑ i ∈ B, q i = 0 := by simp [hB_empty]
      rw [hL1]
      have : (∑ i ∈ A, p i) - ∑ i ∈ A, q i = 0 := by linarith [hP_split, hQ_split]
      rw [this]
      norm_num
      exact (klDiv_nonneg_and_eq_zero_iff p q hp hq hsp hsq).1
    · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
      have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB_empty
      have hQA_pos : 0 < ∑ i ∈ A, q i := Finset.sum_pos (fun i _ => hq i) hA_ne
      have hQB_pos : 0 < ∑ i ∈ B, q i := Finset.sum_pos (fun i _ => hq i) hB_ne
      set a := ∑ i ∈ A, p i
      set b := ∑ i ∈ A, q i
      have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => hp i
      have ha1 : a ≤ 1 := by
        have : 0 ≤ ∑ i ∈ B, p i := Finset.sum_nonneg fun i _ => hp i
        linarith [hP_split]
      have hb1 : b < 1 := by linarith [hQ_split, hQB_pos]
      have h1ma : ∑ i ∈ B, p i = 1 - a := by linarith [hP_split]
      have h1mb : ∑ i ∈ B, q i = 1 - b := by linarith [hQ_split]
      have hlsA := log_sum_ineq A p q (fun i _ => hp i) (fun i _ => hq i) hQA_pos
      have hlsB := log_sum_ineq B p q (fun i _ => hp i) (fun i _ => hq i) hQB_pos
      rw [h1ma, h1mb] at hlsB
      have hbin := binary_pinsker ha0 ha1 hQA_pos hb1
      have heq_if : (if 1 - a = 0 then (0 : ℝ) else (1 - a) * Real.log ((1 - a) / (1 - b))) =
          (if a = 1 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
        by_cases ha1' : a = 1
        · simp [ha1']
        · have : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1')
          simp [ha1', this]
      rw [heq_if] at hlsB
      have hsq_eq : (1 / 2 : ℝ) * (∑ i : Fin r, |p i - q i|) ^ 2 = 2 * (a - b) ^ 2 := by
        rw [hL1]; ring
      rw [hsq_eq, hKL_split]
      linarith

/-- **Sec. 2, p. 11 Normalization Constant Sandwich & POVM-Induced Seminorm `O(1/√n)` Scaling**:
1. If `L_max / poly_n ≤ c_n ≤ L_max` (`L_max > 0`, `poly_n ≥ 1`), then
   `0 ≤ (Real.log L_max - Real.log c_n) / n ≤ Real.log poly_n / n`;
2. If `klDiv fbar (E σ) ≤ C / n` (`C ≥ 0`, `n > 0`), then the POVM-induced `ℓ₁` distance
   satisfies `∑ i, |fbar i - E σ i| ≤ √(2 * C) / √n` (i.e., `O(1 / √n)` error bars, pp. 4, 11). -/
public theorem independent_decay_and_povm_seminorm_scaling {r n : ℕ} (hn : 0 < n)
    {L_max c_n poly_n C : ℝ} (hL : 0 < L_max) (hpoly : 1 ≤ poly_n)
    (hc_lo : L_max / poly_n ≤ c_n) (hc_hi : c_n ≤ L_max)
    (fbar Eσ : Fin r → ℝ) (hf : ∀ i, 0 ≤ fbar i) (hE : ∀ i, 0 < Eσ i)
    (hsf : ∑ i : Fin r, fbar i = 1) (hsE : ∑ i : Fin r, Eσ i = 1)
    (hC : 0 ≤ C) (hkl : klDiv fbar Eσ ≤ C / n) :
    (0 ≤ (Real.log L_max - Real.log c_n) / n ∧
      (Real.log L_max - Real.log c_n) / n ≤ Real.log poly_n / n) ∧
    (∑ i : Fin r, |fbar i - Eσ i|) ≤ Real.sqrt (2 * C) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpoly_pos : 0 < poly_n := by linarith
  have hc_pos : 0 < c_n := lt_of_lt_of_le (div_pos hL hpoly_pos) hc_lo
  have hlog_hi : Real.log c_n ≤ Real.log L_max := Real.log_le_log hc_pos hc_hi
  have hlog_lo : Real.log L_max - Real.log poly_n ≤ Real.log c_n := by
    have h := Real.log_le_log (div_pos hL hpoly_pos) hc_lo
    rwa [Real.log_div hL.ne' hpoly_pos.ne'] at h
  refine ⟨⟨div_nonneg (by linarith) hn_pos.le,
      div_le_div_of_nonneg_right (by linarith) hn_pos.le⟩, ?_⟩
  have hpin := pinsker_inequality_discrete fbar Eσ hf hE hsf hsE
  have hsq : (∑ i : Fin r, |fbar i - Eσ i|) ^ 2 ≤ (2 * C) / n := by
    rw [mul_div_assoc]
    linarith
  have hnn : 0 ≤ ∑ i : Fin r, |fbar i - Eσ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc ∑ i : Fin r, |fbar i - Eσ i|
      = Real.sqrt ((∑ i : Fin r, |fbar i - Eσ i|) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((2 * C) / n) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * C) / Real.sqrt n := Real.sqrt_div (by linarith) _

/-- **Asymptotic Confidence-Region Radius Bound & Convergence to Zero**:
For any fixed dimension `d ≥ 2` and failure tolerance `ε ∈ (0, 1]`, the repaired Corollary 1
enlargement radius
`δ(n) = √((4 / n) * (ln(2 / ε) + 2 ln dim(2n, d²)))`
satisfies the explicit `O(√(d² ln n / n))` upper bound and converges to `0` as `n → ∞`. -/
public theorem confidence_radius_asymptotic_vanishes {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ n : ℕ, 1 ≤ n →
      (4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2))) ≤
        (4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * ((d ^ 2 - 1 : ℕ) : ℝ) * Real.log (2 * n + 1))) ∧
    Tendsto (fun n : ℕ =>
      Real.sqrt ((4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2)))))
      atTop (nhds 0) := by
  have hd2_ge1 : 1 ≤ d ^ 2 := by nlinarith
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2))) ≤
        (4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * ((d ^ 2 - 1 : ℕ) : ℝ) * Real.log (2 * n + 1)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdim_pos : (0 : ℝ) < symDim (2 * n) (d ^ 2) :=
      Nat.cast_pos.mpr (symDim_pos (2 * n) hd2_ge1)
    have hdim_le : (symDim (2 * n) (d ^ 2) : ℝ) ≤ ((2 * n + 1 : ℝ)) ^ (d ^ 2 - 1) := by
      exact_mod_cast symDim_le_pow (2 * n) hd2_ge1
    have hlog_le : Real.log (symDim (2 * n) (d ^ 2)) ≤
        ((d ^ 2 - 1 : ℕ) : ℝ) * Real.log (2 * n + 1) := by
      calc Real.log (symDim (2 * n) (d ^ 2))
          ≤ Real.log (((2 * n + 1 : ℝ)) ^ (d ^ 2 - 1)) := Real.log_le_log hdim_pos hdim_le
        _ = ((d ^ 2 - 1 : ℕ) : ℝ) * Real.log (2 * n + 1) := Real.log_pow _ _
    have h4n_nn : 0 ≤ 4 / (n : ℝ) := by positivity
    nlinarith
  refine ⟨hbound, ?_⟩
  have hlog2ε_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
  have hupper_tendsto :
      Tendsto (fun n : ℕ =>
        (4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * ((d ^ 2 - 1 : ℕ) : ℝ) * Real.log (2 * n + 1)))
        atTop (nhds 0) := by
    have hterm1 : Tendsto (fun n : ℕ => 4 * Real.log (2 / ε) / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := 4 * Real.log (2 / ε))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hlog_div : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
      have hsub : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hcomp : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1))
          atTop (nhds 0) := by
        have hlin : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
            tendsto_const_nhds
        exact hsub.comp hlin
      have hrat : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / (n : ℝ)) atTop (nhds 2) := by
        have h1 : Tendsto (fun n : ℕ => 2 + (n : ℝ)⁻¹) atTop (nhds (2 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn']
      have hmul := hcomp.mul hrat
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]
    have hterm2 : Tendsto (fun n : ℕ =>
        (8 * ((d ^ 2 - 1 : ℕ) : ℝ)) * (Real.log (2 * (n : ℝ) + 1) / (n : ℝ))) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := 8 * ((d ^ 2 - 1 : ℕ) : ℝ))).mul hlog_div
    have hadd := hterm1.add hterm2
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    ring
  have hsq_tendsto :
      Tendsto (fun n : ℕ =>
        (4 / (n : ℝ)) * (Real.log (2 / ε) + 2 * Real.log (symDim (2 * n) (d ^ 2))))
        atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hupper_tendsto
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hdim_ge1 : (1 : ℝ) ≤ symDim (2 * n) (d ^ 2) :=
        Nat.one_le_cast.mpr (symDim_pos (2 * n) hd2_ge1)
      have hlog_nn : 0 ≤ Real.log (symDim (2 * n) (d ^ 2)) := Real.log_nonneg hdim_ge1
      have h4n_nn : 0 ≤ 4 / (n : ℝ) := by positivity
      nlinarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact hbound n hn
  have hres := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  simpa [Function.comp_def, Real.sqrt_zero] using hres

/-- **Footnote [45] (p. 5) Bloch Sphere Disc Area & Covering Number Lower Bound**:
A spherical cap of great-circle radius `Δ > 0` on the Bloch sphere has area
`2 π (1 - cos Δ) ≤ π Δ²`, so at least `4 / Δ²` such caps are needed to cover the full Bloch
sphere of area `4 π`. -/
public theorem bloch_sphere_covering_fn45 {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔπ : Δ ≤ Real.pi) :
    2 * Real.pi * (1 - Real.cos Δ) ≤ Real.pi * Δ ^ 2 ∧
    4 / Δ ^ 2 ≤ (4 * Real.pi) / (2 * Real.pi * (1 - Real.cos Δ)) := by
  have hcos : 1 - Δ ^ 2 / 2 ≤ Real.cos Δ := Real.one_sub_sq_div_two_le_cos
  have h1mcos_pos : 0 < 1 - Real.cos Δ := by
    have hlt : Real.cos Δ < 1 := by
      have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hΔ0.le, hΔπ⟩ hΔ0
      simpa using this
    linarith
  have harea : 2 * Real.pi * (1 - Real.cos Δ) ≤ Real.pi * Δ ^ 2 := by
    nlinarith [Real.pi_pos]
  refine ⟨harea, ?_⟩
  have hden1 : 0 < 2 * Real.pi * (1 - Real.cos Δ) := by positivity
  have hden2 : 0 < Real.pi * Δ ^ 2 := by positivity
  calc 4 / Δ ^ 2
      = (4 * Real.pi) / (Real.pi * Δ ^ 2) := by field_simp [Real.pi_ne_zero]
    _ ≤ (4 * Real.pi) / (2 * Real.pi * (1 - Real.cos Δ)) :=
        div_le_div_of_nonneg_left (by positivity) hden1 harea

/-- **Appendix C/D Corollary 5 (p. 20 line 1534, p. 22 line 1713)**:
For qubit Holevo covariant estimation (`d = 2`) and any moment `ℓ ≤ n`, the exact Fourier
coefficient `c(n, ℓ) = n! (n + 1)! / ((n - ℓ)! (n + ℓ + 1)!)` satisfies
`1 - ℓ (ℓ + 1) / (n + 2) ≤ c(n, ℓ) ≤ 1`. -/
public theorem qubit_holevo_fourier_coeff_bounds_cor5 {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    let c : ℝ := ((n.factorial * (n + 1).factorial : ℕ) : ℝ) /
      (((n - ℓ).factorial * (n + ℓ + 1).factorial : ℕ) : ℝ)
    1 - ((ℓ * (ℓ + 1) : ℕ) : ℝ) / (n + 2 : ℝ) ≤ c ∧ c ≤ 1 := by
  intro c
  have hprod : c = ∏ i ∈ Finset.range ℓ, ((n - i : ℕ) : ℝ) / ((n + 2 + i : ℕ) : ℝ) := by
    induction ℓ with
    | zero =>
      dsimp only [c]
      simp only [Nat.sub_zero, Nat.add_zero, Finset.range_zero, Finset.prod_empty]
      have hne : ((n.factorial * (n + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      exact div_self hne
    | succ k ih =>
      have hk : k ≤ n := Nat.le_of_succ_le hℓ
      rw [Finset.prod_range_succ, ← ih hk]
      dsimp only [c]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hfac1 : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
        conv_lhs => rw [hsub, Nat.factorial_succ]
        rw [← hsub]
      have hfac2 : (n + (k + 1) + 1).factorial = (n + 2 + k) * (n + k + 1).factorial := by
        have h1 : n + (k + 1) + 1 = (n + k + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ]
        have h2 : n + k + 1 + 1 = n + 2 + k := by omega
        rw [h2]
      push_cast [hfac1, hfac2]
      have hne1 : ((n - (k + 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((n + k + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne4 : ((n + 2 + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne1, hne2, hne3, hne4]
  have hprod_le1 : ∀ k : ℕ, ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) / ((n + 2 + i : ℕ) : ℝ) ≤ 1 := by
    intro k
    exact (Finset.prod_induction (fun i => ((n - i : ℕ) : ℝ) / ((n + 2 + i : ℕ) : ℝ))
      (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
      (fun x y hx hy => ⟨mul_nonneg hx.1 hy.1,
        (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans (by rw [one_mul])⟩)
      ⟨zero_le_one, le_rfl⟩
      (fun i _ => ⟨by positivity, by
        rw [div_le_one (by positivity : (0 : ℝ) < ((n + 2 + i : ℕ) : ℝ))]
        exact_mod_cast (show n - i ≤ n + 2 + i by omega)⟩)).2
  have hle1 : c ≤ 1 := by
    rw [hprod]
    exact hprod_le1 ℓ
  have hge : 1 - ((ℓ * (ℓ + 1) : ℕ) : ℝ) / (n + 2 : ℝ) ≤ c := by
    have hbern : ∀ (k : ℕ), k ≤ n →
        1 - ∑ i ∈ Finset.range k, (2 * (i : ℝ) + 2) / (n + 2 : ℝ) ≤
          ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) / ((n + 2 + i : ℕ) : ℝ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.prod_range_succ]
        have hih := ih (Nat.le_of_succ_le hk)
        have hprod_le : ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) / ((n + 2 + i : ℕ) : ℝ) ≤ 1 :=
          hprod_le1 k
        have hprod_nn : 0 ≤ ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) / ((n + 2 + i : ℕ) : ℝ) :=
          Finset.prod_nonneg fun i _ => by positivity
        have hstep : 1 - (2 * (k : ℝ) + 2) / (n + 2 : ℝ) ≤
            ((n - k : ℕ) : ℝ) / ((n + 2 + k : ℕ) : ℝ) := by
          have hni : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          have hden1 : (0 : ℝ) < n + 2 := by positivity
          have hcast : ((n + 2 + k : ℕ) : ℝ) = (n : ℝ) + 2 + (k : ℝ) := by push_cast; ring
          rw [hni, hcast]
          have h1 : 1 - (2 * (k : ℝ) + 2) / ((n : ℝ) + 2) =
              ((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) + 2) := by field_simp [hden1.ne']; ring
          rw [h1, div_le_div_iff₀ hden1 (by linarith)]
          nlinarith
        have hterm_nn : 0 ≤ (2 * (k : ℝ) + 2) / (n + 2 : ℝ) := by positivity
        nlinarith
    have hsum_nat : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * (i : ℝ) + 2) = ((m * (m + 1) : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hsum_id : ∑ i ∈ Finset.range ℓ, (2 * (i : ℝ) + 2) / (n + 2 : ℝ) =
        ((ℓ * (ℓ + 1) : ℕ) : ℝ) / (n + 2 : ℝ) := by
      rw [← Finset.sum_div, hsum_nat ℓ]
    rw [hprod, ← hsum_id]
    exact hbern ℓ hℓ
  exact ⟨hge, hle1⟩

/-- **Appendix A, Theorem 2 (Finite-Dimensional Complex Polarization Uniqueness, p. 12)**:
Any linear operator `B : Matrix I I ℂ` on a finite-dimensional complex Hilbert space whose
diagonal expectation `⟨x|B|x⟩` vanishes for all `x : I → ℂ` must be identically zero (`B = 0`),
by the exact polarization identity
`4 ⟨x|B|y⟩ = ⟨x+y|B|x+y⟩ - ⟨x-y|B|x-y⟩ - i⟨x+iy|B|x+iy⟩ + i⟨x-iy|B|x-iy⟩`. -/
public theorem complex_polarization_uniqueness {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (hQ : ∀ x : I → ℂ, star x ⬝ᵥ (B *ᵥ x) = 0) :
    B = 0 := by
  have hpol : ∀ x y : I → ℂ, star x ⬝ᵥ (B *ᵥ y) = 0 := by
    intro x y
    have h1 := hQ (x + y)
    have h2 := hQ (x - y)
    have h3 := hQ (x + Complex.I • y)
    have h4 := hQ (x - Complex.I • y)
    have hexp : ∀ a b : I → ℂ,
        star (a + b) ⬝ᵥ (B *ᵥ (a + b)) =
        star a ⬝ᵥ (B *ᵥ a) + star a ⬝ᵥ (B *ᵥ b) + star b ⬝ᵥ (B *ᵥ a) + star b ⬝ᵥ (B *ᵥ b) := by
      intro a b
      rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      ring
    have hsub : ∀ a b : I → ℂ,
        star (a - b) ⬝ᵥ (B *ᵥ (a - b)) =
        star a ⬝ᵥ (B *ᵥ a) - star a ⬝ᵥ (B *ᵥ b) - star b ⬝ᵥ (B *ᵥ a) + star b ⬝ᵥ (B *ᵥ b) := by
      intro a b
      rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      ring
    rw [hexp] at h1 h3
    rw [hsub] at h2 h4
    have hxy_sum : star x ⬝ᵥ (B *ᵥ y) + star y ⬝ᵥ (B *ᵥ x) = 0 := by
      have := hQ x; have := hQ y; linear_combination (h1 - h2) / 2
    have hI_star : star (Complex.I • y) = (-Complex.I) • star y := by
      rw [star_smul, Complex.star_def, Complex.conj_I]
    have hxy_I : Complex.I * (star x ⬝ᵥ (B *ᵥ y)) - Complex.I * (star y ⬝ᵥ (B *ᵥ x)) = 0 := by
      have hA : star x ⬝ᵥ (B *ᵥ (Complex.I • y)) = Complex.I * (star x ⬝ᵥ (B *ᵥ y)) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hB : star (Complex.I • y) ⬝ᵥ (B *ᵥ x) = -Complex.I * (star y ⬝ᵥ (B *ᵥ x)) := by
        rw [hI_star, smul_dotProduct, smul_eq_mul]
      rw [hA, hB] at h3 h4
      linear_combination (h3 - h4) / 2
    have hdiff : star x ⬝ᵥ (B *ᵥ y) - star y ⬝ᵥ (B *ᵥ x) = 0 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination hxy_I
    linear_combination (hxy_sum + hdiff) / 2
  ext i j
  let ei : I → ℂ := fun k => if k = i then 1 else 0
  let ej : I → ℂ := fun k => if k = j then 1 else 0
  have h := hpol ei ej
  have heval : star ei ⬝ᵥ (B *ᵥ ej) = B i j := by
    simp only [dotProduct, Matrix.mulVec, ei, ej, Pi.star_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heval] at h
  exact h

end QatlibQuantumMeasurement.Papers.ChrRenner12
