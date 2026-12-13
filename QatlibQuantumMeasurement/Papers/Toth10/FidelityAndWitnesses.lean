module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.Toth10.PermutationalInvariance

/-!
# Permutationally Invariant Quantum Tomography: Observation 2, Fidelity Bounds & 4-Qubit Witnesses

Companion module to `PermutationalInvariance.lean` completing the formalization of
G. Tóth, W. Wieczorek, D. Gross, R. Krischek, C. Schwemmer, and H. Weinfurter,
*Permutationally Invariant Quantum Tomography*,
Phys. Rev. Lett. 105, 250403 (2010), arXiv:1005.3313v4:

1. **Uhlmann Squared Fidelity & Separate Concavity (`SM p. 5`, `Eqs. S12–S13`)**:
   - Spectral PSD matrix square root `psdSqrt`, uniqueness on PSD matrices (`psdSqrt_sq_eq`),
     and Uhlmann squared fidelity `uhlmannFidelitySq ρ σ = (Tr √(√ρ σ √ρ))²`;
   - Core superadditivity inequality `(Tr √(∑_r B_r))² ≥ ∑_r (Tr √B_r)²` via spectral
     Cauchy–Schwarz, yielding separate concavity `F(ρ, ∑_r p_r σ_r) ≥ ∑_r p_r F(ρ, σ_r)`,
     `Eq. (S12)` `F(ρ, P ρ P / Tr(P ρ)) = Tr(P ρ)`, and block-decoherence `Eq. (S13)`
     `F(ρ, ∑_r P_r ρ P_r) ≥ ⟨P_1⟩² + (1 - ⟨P_1⟩)² / (K - 1)`.
2. **Observation 2 (`pp. 2–3`)**:
   - Explicit `N`-qubit Dicke states `|D_N^{(n)}⟩` (`n = 0, …, N`) and symmetric-subspace
     projector `P_s = ∑_{n=0}^N |D_N^{(n)}⟩⟨D_N^{(n)}| = (1/N!) ∑_{σ ∈ S_N} Π_σ`;
   - Exact global bound `F(ρ, ρ_PI) ≥ ⟨P_s⟩_ρ²` for all `N` and all `N`-qubit density matrices `ρ`.
3. **Information-Loss Bounds (`Eqs. S24–S26`, p. 7)**:
   - Polar unitary factorization `A B U = √(A B² A)` and complete finite-dimensional proof of
     Fuchs–van de Graaf `Eq. (S25)`: `(1/2) ‖ρ - σ‖_tr ≤ √(1 - F(ρ, σ))`;
   - Projector trace-norm inequality `Eq. (S26)`: `|Tr(P ρ) - Tr(P σ)| ≤ (1/2) ‖ρ - σ‖_tr`;
   - Pure-state overlap difference bound `Eq. (S24)`:
     `|⟨Ψ|ρ|Ψ⟩ - ⟨Ψ|ρ_PI|Ψ⟩| ≤ √(1 - F(ρ, ρ_PI))`.
4. **Four-Qubit Three-Setting Witnesses (`p. 3` & `Eqs. S15–S18`, p. 6)**:
   - Exact `16 × 16` operator positivity of
     `P_s^{(4)} - [(J_x⁴ + J_y⁴ + J_z⁴) - (J_x² + J_y² + J_z²)] / 18 ≥ 0`
     via its exact rank-3 outer-product decomposition, proved tight (`= 1`) on `|D_4^{(2)}⟩`;
   - Exact `16 × 16` operator positivity of `W_{D(4,2)}^{(P3)} - 3 W_{D(4,2)}^{(P)} ≥ 0`
     (`Eqs. S15–S17`) via its exact rank-7 outer-product decomposition, yielding
     `F_{D(4,2)}(ρ) ≥ 2/3 - (1/3) ⟨W_{D(4,2)}^{(P3)}⟩_ρ` (`Eq. S18`), proved tight on `|D_4^{(2)}⟩`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder BigOperators

namespace QatlibQuantumMeasurement.Papers.Toth10

/-! ## Section 1: Spectral PSD Square Root, Trace Norm & Uhlmann Squared Fidelity -/

/-- Spectral positive semidefinite square root `√A = U diag(√λ_i) U†` for `A ≥ 0`. -/
noncomputable def psdSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hA.isHermitian.eigenvalues
  U * Matrix.diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) * Uᴴ

lemma psdSqrt_herm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA)ᴴ = psdSqrt hA := by
  unfold psdSqrt
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j
  simp [Matrix.diagonal_apply]

lemma psdSqrt_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).PosSemidef := by
  unfold psdSqrt
  have hd : (Matrix.diagonal fun i : ι => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => ?_
    exact Complex.le_def.mpr ⟨Real.sqrt_nonneg _, rfl⟩
  simpa only [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same
    (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)

lemma psdSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    psdSqrt hA * psdSqrt hA = A := by
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hA.isHermitian.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := hA.eigenvalues_nonneg
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  calc psdSqrt hA * psdSqrt hA
      = U * Matrix.diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) * Uᴴ := by
        unfold psdSqrt; dsimp only [U, ev]; simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ))) * Uᴴ := by
        rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        have hf : (fun i : ι => ((Real.sqrt (ev i) : ℝ) : ℂ) * ((Real.sqrt (ev i) : ℝ) : ℂ)) =
            (fun i : ι => (ev i : ℂ)) := by
          funext i
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev i)]
        rw [hf]
    _ = A := hspec.symm

lemma psdSqrt_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).trace = ((∑ i : ι, Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  unfold psdSqrt
  rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]

lemma psdSqrt_trace_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ (psdSqrt hA).trace.re := by
  rw [psdSqrt_trace hA, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

/-- Trace of any PSD matrix is real and nonnegative, and `Tr(A B).re ≥ 0` for PSD `A, B`. -/
lemma trace_mul_posSemidef_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let V : Matrix ι ι ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hB.isHermitian.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := hB.eigenvalues_nonneg
  have hBspec : B = V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hB.isHermitian.spectral_theorem
  let C : Matrix ι ι ℂ := Vᴴ * A * V
  have hC : C.PosSemidef := hA.conjTranspose_mul_mul_same V
  have htr : (A * B).trace = ∑ i : ι, C i i * (ev i : ℂ) := by
    calc (A * B).trace
        = (A * (V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ)).trace := by rw [hBspec]
      _ = (Vᴴ * A * V * Matrix.diagonal (fun i => (ev i : ℂ))).trace := by
          rw [← Matrix.mul_assoc A, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
      _ = (C * Matrix.diagonal (fun i => (ev i : ℂ))).trace := rfl
      _ = ∑ i : ι, C i i * (ev i : ℂ) := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag : (0 : ℂ) ≤ C i i := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (Pi.single i 1)
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (C *ᵥ Pi.single i 1) = C i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [hval] at hq
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (Complex.le_def.mp hdiag).1 (hev i)

/-- Trace uniqueness of PSD square root: if `X ≥ 0` and `Y ≥ 0` satisfy `X * X = Y * Y`,
then `X.trace.re = Y.trace.re` (in fact `X = Y`). -/
lemma trace_eq_of_posSemidef_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) (hsq : X * X = Y * Y) :
    X.trace = Y.trace := by
  -- One-sided bound `X.trace.re ≤ Y.trace.re` in the eigenbasis of `Y`:
  have hle : ∀ {P Q : Matrix ι ι ℂ}, P.PosSemidef → Q.PosSemidef → P * P = Q * Q →
      P.trace.re ≤ Q.trace.re := by
    intro P Q hP hQ hPQ
    let U : Matrix ι ι ℂ := (hQ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    let ev : ι → ℝ := hQ.isHermitian.eigenvalues
    have hev : ∀ i, 0 ≤ ev i := hQ.eigenvalues_nonneg
    have hU'U : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hQ.isHermitian.eigenvectorUnitary.2
    have hUU' : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hQ.isHermitian.eigenvectorUnitary.2
    have hQspec : Q = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hQ.isHermitian.spectral_theorem
    let R : Matrix ι ι ℂ := Uᴴ * P * U
    have hR_psd : R.PosSemidef := hP.conjTranspose_mul_mul_same U
    have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
    have hR2 : R * R = Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) := by
      calc R * R = Uᴴ * P * (U * Uᴴ) * P * U := by dsimp only [R]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * (P * P) * U := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * (Q * Q) * U := by rw [hPQ]
        _ = (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) := by
            rw [hQspec]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ)) := by
            rw [hU'U, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
        _ = Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext i; push_cast; ring
    have hP_tr : P.trace.re = ∑ i : ι, (R i i).re := by
      have h1 : P.trace = R.trace := by
        dsimp only [R]
        rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
      rw [h1, Matrix.trace, Complex.re_sum]
      rfl
    have hQ_tr : Q.trace.re = ∑ i : ι, ev i := by
      have h1 : Q.trace = ((∑ i : ι, ev i : ℝ) : ℂ) := by
        conv_lhs => rw [hQspec]
        rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]
      rw [h1, Complex.ofReal_re]
    rw [hP_tr, hQ_tr]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag_nn : 0 ≤ (R i i).re := by
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR_psd).2 (Pi.single i 1)
      have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single i 1) = R i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hval] at hq
      exact (Complex.le_def.mp hq).1
    have hR2_ii : ((R * R) i i).re = ∑ j : ι, Complex.normSq (R i j) := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : R j i = star (R i j) := by
        have := congrFun (congrFun hR_herm j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hR2_ev : ((R * R) i i).re = ev i ^ 2 := by
      rw [hR2, Matrix.diagonal_apply_eq, Complex.ofReal_re]
    have hsq_le : (R i i).re ^ 2 ≤ ev i ^ 2 := by
      have hnsq : (R i i).re ^ 2 ≤ Complex.normSq (R i i) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (R i i).im]
      have hle_sum : Complex.normSq (R i i) ≤ ∑ j : ι, Complex.normSq (R i j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
      linarith
    nlinarith [hsq_le, hdiag_nn, hev i]
  have hre : X.trace.re = Y.trace.re :=
    le_antisymm (hle hX hY hsq) (hle hY hX hsq.symm)
  have him0 : ∀ {P : Matrix ι ι ℂ}, P.PosSemidef → P.trace.im = 0 := fun {P} hP => by
    have hconj : star P.trace = P.trace := by
      rw [← Matrix.trace_conjTranspose, hP.isHermitian.eq]
    have hst := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at hst
    linarith
  exact Complex.ext hre ((him0 hX).trans (him0 hY).symm)

/-- For any PSD `ρ` and `σ`, `√ρ σ √ρ` is PSD. -/
lemma sqrt_sandwich_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (psdSqrt hρ * σ * psdSqrt hρ).PosSemidef := by
  have h1 := hσ.conjTranspose_mul_mul_same (psdSqrt hρ)
  rw [psdSqrt_herm hρ] at h1
  simpa only [Matrix.mul_assoc] using h1

/-- Uhlmann squared fidelity `F(ρ, σ) = (Tr √(√ρ σ √ρ))²` (Eqs. S12, S13, S24, S25). -/
noncomputable def uhlmannFidelitySq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : ℝ :=
  ((psdSqrt (sqrt_sandwich_posSemidef hρ hσ)).trace.re) ^ 2

/-- Trace norm `‖H‖_tr = ∑_i |λ_i(H)|` of any finite-dimensional Hermitian matrix `H`. -/
noncomputable def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : ℝ :=
  ∑ i : ι, |hH.eigenvalues i|

/-- **Core Superadditivity of Squared Trace-Square-Root**:
For any finite family of PSD matrices `B_1, …, B_K ≥ 0`,
`(Tr √(∑_r B_r))² ≥ ∑_r (Tr √B_r)²`. -/
theorem trace_sqrt_sum_sq_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (B : Fin K → Matrix ι ι ℂ) (hB : ∀ r, (B r).PosSemidef) :
    have hsum : (∑ r : Fin K, B r).PosSemidef :=
      Finset.sum_induction _ (fun (M : Matrix ι ι ℂ) => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun r _ => hB r)
    ∑ r : Fin K, ((psdSqrt (hB r)).trace.re) ^ 2 ≤ ((psdSqrt hsum).trace.re) ^ 2 := by
  intro hsum
  let A : Matrix ι ι ℂ := psdSqrt hsum
  have hA_psd : A.PosSemidef := psdSqrt_posSemidef hsum
  let U : Matrix ι ι ℂ := (hA_psd.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let lam : ι → ℝ := hA_psd.isHermitian.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hA_psd.eigenvalues_nonneg
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA_psd.isHermitian.eigenvectorUnitary.2
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA_psd.isHermitian.eigenvectorUnitary.2
  have hAspec : A = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA_psd.isHermitian.spectral_theorem
  have hAtr : A.trace.re = ∑ i : ι, lam i := by
    have h1 : A.trace = ((∑ i : ι, lam i : ℝ) : ℂ) := by
      conv_lhs => rw [hAspec]
      rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]
    rw [h1, Complex.ofReal_re]
  -- Conjugated square roots `Y r = Uᴴ √(B r) U`:
  let Y : Fin K → Matrix ι ι ℂ := fun r => Uᴴ * psdSqrt (hB r) * U
  have hY_psd : ∀ r, (Y r).PosSemidef := fun r =>
    (psdSqrt_posSemidef (hB r)).conjTranspose_mul_mul_same U
  have hY_herm : ∀ r, (Y r)ᴴ = Y r := fun r => (hY_psd r).isHermitian.eq
  have hY_tr : ∀ r, (psdSqrt (hB r)).trace.re = ∑ i : ι, (Y r i i).re := fun r => by
    have h1 : (psdSqrt (hB r)).trace = (Y r).trace := by
      dsimp only [Y]; rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
    rw [h1, Matrix.trace, Complex.re_sum]; rfl
  -- Diagonal bound `∑_r ((Y r)_{ii}.re)² ≤ lam_i²` for every `i : ι`:
  have hdiag_bd : ∀ i : ι, ∑ r : Fin K, ((Y r i i).re) ^ 2 ≤ lam i ^ 2 := by
    intro i
    have hsumY2 : ∑ r : Fin K, Y r * Y r = Matrix.diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) := by
      have hterm : ∀ r : Fin K, Y r * Y r = Uᴴ * B r * U := fun r => by
        calc Y r * Y r = Uᴴ * psdSqrt (hB r) * (U * Uᴴ) * psdSqrt (hB r) * U := by
              dsimp only [Y]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * (psdSqrt (hB r) * psdSqrt (hB r)) * U := by
              rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * B r * U := by rw [psdSqrt_mul_self (hB r)]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
      calc Uᴴ * (∑ r : Fin K, B r) * U
          = Uᴴ * (A * A) * U := by rw [psdSqrt_mul_self hsum]
        _ = (Uᴴ * U) * Matrix.diagonal (fun j => (lam j : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun j => (lam j : ℂ)) * (Uᴴ * U) := by
            rw [hAspec]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (lam j : ℂ)) * Matrix.diagonal (fun j => (lam j : ℂ)) := by
            rw [hU'U, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
        _ = Matrix.diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext j; push_cast; ring
    have hii : (∑ r : Fin K, ((Y r * Y r) i i).re) = lam i ^ 2 := by
      have h1 := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hsumY2
      simp only [Matrix.sum_apply, Complex.re_sum, Matrix.diagonal_apply_eq, Complex.ofReal_re] at h1
      exact h1
    rw [← hii]
    refine Finset.sum_le_sum fun r _ => ?_
    have hY2_re : ((Y r * Y r) i i).re = ∑ j : ι, Complex.normSq (Y r i j) := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : Y r j i = star (Y r i j) := by
        have := congrFun (congrFun (hY_herm r) j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hY2_re]
    have h1 : (Y r i i).re ^ 2 ≤ Complex.normSq (Y r i i) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (Y r i i).im]
    exact le_trans h1 (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
  -- Split indices into `S = {i | 0 < lam i}` (when `lam i = 0`, `(Y r)_{ii}.re = 0` for all `r`!):
  let S : Finset ι := Finset.univ.filter (fun i : ι => 0 < lam i)
  have hzero_off : ∀ (r : Fin K) (i : ι), i ∉ S → (Y r i i).re = 0 := by
    intro r i hi
    have hlam0 : lam i = 0 := by
      have hnot : ¬ 0 < lam i := by simpa [S] using hi
      exact le_antisymm (not_lt.mp hnot) (hlam_nn i)
    have hbd := hdiag_bd i
    rw [hlam0, zero_pow (by norm_num)] at hbd
    have hsum0 : ∑ r' : Fin K, ((Y r' i i).re) ^ 2 = 0 :=
      le_antisymm hbd (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hr0 : ((Y r i i).re) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 r (Finset.mem_univ r)
    exact sq_eq_zero_iff.mp hr0
  have hsum_lam_S : ∑ i ∈ S, lam i = A.trace.re := by
    rw [hAtr]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    have hnot : ¬ 0 < lam i := by simpa [S] using hi
    exact le_antisymm (not_lt.mp hnot) (hlam_nn i)
  have hcs_r : ∀ r : Fin K,
      ((psdSqrt (hB r)).trace.re) ^ 2 ≤
        A.trace.re * ∑ i ∈ S, ((Y r i i).re) ^ 2 / lam i := by
    intro r
    have htr_S : (psdSqrt (hB r)).trace.re =
        ∑ i ∈ S, Real.sqrt (lam i) * ((Y r i i).re / Real.sqrt (lam i)) := by
      rw [hY_tr r]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hzero_off r i hi)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpos : 0 < lam i := (Finset.mem_filter.mp hi).2
      have hsne : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [hsne]
    rw [htr_S]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun i => Real.sqrt (lam i)) (fun i => (Y r i i).re / Real.sqrt (lam i))
    have h1 : ∑ i ∈ S, (Real.sqrt (lam i)) ^ 2 = A.trace.re := by
      rw [← hsum_lam_S]
      refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (le_of_lt (Finset.mem_filter.mp hi).2)
    have h2 : ∑ i ∈ S, ((Y r i i).re / Real.sqrt (lam i)) ^ 2 =
        ∑ i ∈ S, ((Y r i i).re) ^ 2 / lam i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [div_pow, Real.sq_sqrt (le_of_lt (Finset.mem_filter.mp hi).2)]
    rw [h1, h2] at hcs
    exact hcs
  calc ∑ r : Fin K, ((psdSqrt (hB r)).trace.re) ^ 2
      ≤ ∑ r : Fin K, A.trace.re * ∑ i ∈ S, ((Y r i i).re) ^ 2 / lam i :=
        Finset.sum_le_sum fun r _ => hcs_r r
    _ = A.trace.re * ∑ i ∈ S, (∑ r : Fin K, ((Y r i i).re) ^ 2) / lam i := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div]
    _ ≤ A.trace.re * ∑ i ∈ S, lam i ^ 2 / lam i := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (psdSqrt_trace_re_nonneg hsum)
        exact div_le_div_of_nonneg_right (hdiag_bd i) (le_of_lt (Finset.mem_filter.mp hi).2)
    _ = A.trace.re * A.trace.re := by
        congr 1
        rw [← hsum_lam_S]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hpos : lam i ≠ 0 := ne_of_gt (Finset.mem_filter.mp hi).2
        field_simp [hpos]
    _ = ((psdSqrt hsum).trace.re) ^ 2 := by ring

/-- **SM p. 5 Separate Concavity, Eq. (S12), and Block-Decoherence Eq. (S13)**:
1. **Separate concavity of Uhlmann squared fidelity**: for any states `ρ`, `σ_1, …, σ_K` and
   probabilities `p_r ≥ 0`, `F(ρ, ∑_r p_r σ_r) ≥ ∑_r p_r F(ρ, σ_r)`;
2. **Eq. (S12)**: for any orthogonal projector `P` (`Pᴴ = P`, `P² = P`) with `p = Tr(P ρ).re > 0`,
   `F(ρ, p⁻¹ P ρ P) = p`;
3. **Eq. (S13)**: for any complete orthogonal resolution `P : Fin K → Matrix ι ι ℂ` (`K ≥ 2`,
   `∑_r P_r = 1`), the block-decohered state `σ = ∑_r P_r ρ P_r` satisfies
   `F(ρ, σ) ≥ ∑_r (Tr(P_r ρ).re)² ≥ (Tr(P_0 ρ).re)² + (1 - Tr(P_0 ρ).re)² / (K - 1)`. -/
theorem uhlmann_fidelity_separate_concavity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) :
    (∀ {K : ℕ} (p : Fin K → ℝ) (σ : Fin K → Matrix ι ι ℂ)
      (hp : ∀ r, 0 ≤ p r) (hσ : ∀ r, (σ r).PosSemidef),
      let σmix := ∑ r : Fin K, (p r : ℂ) • σ r
      have hmix : σmix.PosSemidef :=
        Finset.sum_induction _ (fun (M : Matrix ι ι ℂ) => M.PosSemidef)
          (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
          (fun r _ => (hσ r).smul (Complex.le_def.mpr ⟨hp r, rfl⟩))
      ∑ r : Fin K, p r * uhlmannFidelitySq hρ (hσ r) ≤ uhlmannFidelitySq hρ hmix) ∧
    (∀ (P : Matrix ι ι ℂ) (hPh : Pᴴ = P) (_hP2 : P * P = P),
      let p : ℝ := (P * ρ).trace.re
      ∀ (hp : 0 < p),
      have hPρP : ((p⁻¹ : ℂ) • (P * ρ * P)).PosSemidef := by
        have h1 : (P * ρ * P).PosSemidef := by
          have := hρ.conjTranspose_mul_mul_same P
          rw [hPh] at this; simpa only [Matrix.mul_assoc] using this
        have hpos : (0 : ℂ) ≤ (p⁻¹ : ℂ) := by
          have heq : ((p⁻¹ : ℝ) : ℂ) = (p⁻¹ : ℂ) := by push_cast; rfl
          rw [← heq]; exact Complex.le_def.mpr ⟨inv_nonneg.mpr (le_of_lt hp), rfl⟩
        exact h1.smul hpos
      uhlmannFidelitySq hρ hPρP = p) ∧
    (∀ {K : ℕ} (_hK : 2 ≤ K) (P : Fin K → Matrix ι ι ℂ)
      (hPh : ∀ r, (P r)ᴴ = P r) (_hP2 : ∀ r, P r * P r = P r) (_hPsum : ∑ r : Fin K, P r = 1),
      let σ := ∑ r : Fin K, P r * ρ * P r
      have hσ : σ.PosSemidef :=
        Finset.sum_induction _ (fun (M : Matrix ι ι ℂ) => M.PosSemidef)
          (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun r _ => by
            have := hρ.conjTranspose_mul_mul_same (P r)
            rw [hPh r] at this; simpa only [Matrix.mul_assoc] using this)
      let p0 : ℝ := (P ⟨0, by omega⟩ * ρ).trace.re
      p0 ^ 2 + (1 - p0) ^ 2 / ((K : ℝ) - 1) ≤ uhlmannFidelitySq hρ hσ) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Separate concavity via `trace_sqrt_sum_sq_ge`:
    intro K p σ hp hσ σmix hmix
    let B : Fin K → Matrix ι ι ℂ := fun r => (p r : ℂ) • (psdSqrt hρ * σ r * psdSqrt hρ)
    have hB : ∀ r, (B r).PosSemidef := fun r =>
      (sqrt_sandwich_posSemidef hρ (hσ r)).smul (Complex.le_def.mpr ⟨hp r, rfl⟩)
    have hsum_eq : ∑ r : Fin K, B r = psdSqrt hρ * σmix * psdSqrt hρ := by
      dsimp only [B, σmix]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    have hsuper := trace_sqrt_sum_sq_ge B hB
    have hterm : ∀ r : Fin K,
        ((psdSqrt (hB r)).trace.re) ^ 2 = p r * uhlmannFidelitySq hρ (hσ r) := by
      intro r
      let X : Matrix ι ι ℂ := ((Real.sqrt (p r) : ℝ) : ℂ) • psdSqrt (sqrt_sandwich_posSemidef hρ (hσ r))
      have hX_psd : X.PosSemidef :=
        (psdSqrt_posSemidef _).smul (Complex.le_def.mpr ⟨Real.sqrt_nonneg _, rfl⟩)
      have hX_sq : X * X = psdSqrt (hB r) * psdSqrt (hB r) := by
        rw [psdSqrt_mul_self (hB r)]
        dsimp only [X, B]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, psdSqrt_mul_self, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hp r)]
      have htr := trace_eq_of_posSemidef_sq_eq (psdSqrt_posSemidef (hB r)) hX_psd hX_sq.symm
      have hre := congrArg Complex.re htr
      dsimp only [X] at hre
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      rw [hre, mul_pow, Real.sq_sqrt (hp r)]
      rfl
    have hBsum : (∑ r : Fin K, B r).PosSemidef :=
      Finset.sum_induction B (fun (M : Matrix ι ι ℂ) => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun r _ => hB r)
    have hsum_tr : (psdSqrt hBsum).trace = (psdSqrt (sqrt_sandwich_posSemidef hρ hmix)).trace := by
      refine trace_eq_of_posSemidef_sq_eq (psdSqrt_posSemidef _) (psdSqrt_posSemidef _) ?_
      rw [psdSqrt_mul_self, psdSqrt_mul_self, hsum_eq]
    have hrhs : ((psdSqrt hBsum).trace.re) ^ 2 = uhlmannFidelitySq hρ hmix := by
      rw [hsum_tr]; rfl
    dsimp only at hsuper
    simp_rw [hterm] at hsuper
    rwa [hrhs] at hsuper
  · -- Part 2 (Eq. S12): `F(ρ, p⁻¹ P ρ P) = p`:
    intro P hPh hP2 p hp hPρP
    let X : Matrix ι ι ℂ := (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • (psdSqrt hρ * P * psdSqrt hρ)
    have hP_psd : P.PosSemidef := by
      have h1 : P = Pᴴ * P := by rw [hPh, hP2]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self P
    have hX_psd : X.PosSemidef :=
      (sqrt_sandwich_posSemidef hρ hP_psd).smul
        (Complex.le_def.mpr ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), rfl⟩)
    have hX_sq : X * X = psdSqrt hρ * ((p⁻¹ : ℂ) • (P * ρ * P)) * psdSqrt hρ := by
      dsimp only [X]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      · rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hp)]; push_cast; rfl
      · calc (psdSqrt hρ * P * psdSqrt hρ) * (psdSqrt hρ * P * psdSqrt hρ)
            = psdSqrt hρ * P * (psdSqrt hρ * psdSqrt hρ) * P * psdSqrt hρ := by
              simp only [Matrix.mul_assoc]
          _ = psdSqrt hρ * (P * ρ * P) * psdSqrt hρ := by
              rw [psdSqrt_mul_self hρ]; simp only [Matrix.mul_assoc]
    have htr := trace_eq_of_posSemidef_sq_eq (psdSqrt_posSemidef (sqrt_sandwich_posSemidef hρ hPρP))
      hX_psd (by rw [psdSqrt_mul_self]; exact hX_sq.symm)
    have hX_tr : X.trace.re = Real.sqrt p := by
      dsimp only [X]
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hcyc : (psdSqrt hρ * P * psdSqrt hρ).trace = (P * ρ).trace := by
        rw [Matrix.trace_mul_cycle, psdSqrt_mul_self hρ, Matrix.trace_mul_comm]
      rw [hcyc]
      have hsp_ne : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
      calc (Real.sqrt p)⁻¹ * p = (Real.sqrt p)⁻¹ * (Real.sqrt p * Real.sqrt p) := by
            rw [Real.mul_self_sqrt (le_of_lt hp)]
        _ = Real.sqrt p := by field_simp [hsp_ne]
    unfold uhlmannFidelitySq
    rw [congrArg Complex.re htr, hX_tr, Real.sq_sqrt (le_of_lt hp)]
  · -- Part 3 (Eq. S13): block decoherence `σ = ∑_r P_r ρ P_r`:
    intro K hK P hPh hP2 hPsum σ hσ p0
    let B : Fin K → Matrix ι ι ℂ := fun r => psdSqrt hρ * (P r * ρ * P r) * psdSqrt hρ
    have hB : ∀ r, (B r).PosSemidef := fun r => by
      have hPr : (P r * ρ * P r).PosSemidef := by
        have := hρ.conjTranspose_mul_mul_same (P r)
        rw [hPh r] at this; simpa only [Matrix.mul_assoc] using this
      exact sqrt_sandwich_posSemidef hρ hPr
    have hsum_eq : ∑ r : Fin K, B r = psdSqrt hρ * σ * psdSqrt hρ := by
      dsimp only [B, σ]; rw [Matrix.mul_sum, Matrix.sum_mul]
    have hsuper := trace_sqrt_sum_sq_ge B hB
    have hterm : ∀ r : Fin K, ((psdSqrt (hB r)).trace.re) = (P r * ρ).trace.re := by
      intro r
      have hP_psd : (P r).PosSemidef := by
        have h1 : P r = (P r)ᴴ * P r := by rw [hPh r, hP2 r]
        rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (P r)
      let X : Matrix ι ι ℂ := psdSqrt hρ * P r * psdSqrt hρ
      have hX_psd : X.PosSemidef := sqrt_sandwich_posSemidef hρ hP_psd
      have hX_sq : X * X = B r := by
        dsimp only [X, B]
        calc (psdSqrt hρ * P r * psdSqrt hρ) * (psdSqrt hρ * P r * psdSqrt hρ)
            = psdSqrt hρ * P r * (psdSqrt hρ * psdSqrt hρ) * P r * psdSqrt hρ := by
              simp only [Matrix.mul_assoc]
          _ = psdSqrt hρ * (P r * ρ * P r) * psdSqrt hρ := by
              rw [psdSqrt_mul_self hρ]; simp only [Matrix.mul_assoc]
      have htr := trace_eq_of_posSemidef_sq_eq (psdSqrt_posSemidef (hB r)) hX_psd
        (by rw [psdSqrt_mul_self]; exact hX_sq.symm)
      have hcyc : X.trace = (P r * ρ).trace := by
        dsimp only [X]
        rw [Matrix.trace_mul_cycle, psdSqrt_mul_self hρ, Matrix.trace_mul_comm]
      rw [congrArg Complex.re htr, hcyc]
    have hBsum : (∑ r : Fin K, B r).PosSemidef :=
      Finset.sum_induction B (fun (M : Matrix ι ι ℂ) => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun r _ => hB r)
    have hsum_tr : (psdSqrt hBsum).trace = (psdSqrt (sqrt_sandwich_posSemidef hρ hσ)).trace := by
      refine trace_eq_of_posSemidef_sq_eq (psdSqrt_posSemidef _) (psdSqrt_posSemidef _) ?_
      rw [psdSqrt_mul_self, psdSqrt_mul_self, hsum_eq]
    have hge_sum : ∑ r : Fin K, ((P r * ρ).trace.re) ^ 2 ≤ uhlmannFidelitySq hρ hσ := by
      dsimp only at hsuper
      simp_rw [hterm] at hsuper
      unfold uhlmannFidelitySq
      rwa [congrArg Complex.re hsum_tr] at hsuper
    -- Apply Cauchy–Schwarz to the remaining `K - 1` terms `r ≠ 0`:
    let r0 : Fin K := ⟨0, by omega⟩
    let S : Finset (Fin K) := Finset.univ.erase r0
    have hScard : (S.card : ℝ) = (K : ℝ) - 1 := by
      have h1 : S.card = K - 1 := by simp [S]
      rw [h1, Nat.cast_sub (by omega), Nat.cast_one]
    have hsum_p : ∑ r : Fin K, (P r * ρ).trace.re = 1 := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hPsum, Matrix.one_mul, hρtr,
        Complex.one_re]
    have hsum_S : ∑ r ∈ S, (P r * ρ).trace.re = 1 - p0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin K => (P r * ρ).trace.re)
        (Finset.mem_univ r0)
      dsimp only [p0, r0, S] at hsplit ⊢
      linarith
    have hcs : (1 - p0) ^ 2 ≤ ((K : ℝ) - 1) * ∑ r ∈ S, ((P r * ρ).trace.re) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun r => (P r * ρ).trace.re)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hScard, hsum_S] at h1
      exact h1
    have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hdiv : (1 - p0) ^ 2 / ((K : ℝ) - 1) ≤ ∑ r ∈ S, ((P r * ρ).trace.re) ^ 2 :=
      (div_le_iff₀ hK1_pos).mpr (by linarith)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun r : Fin K => ((P r * ρ).trace.re) ^ 2)
      (Finset.mem_univ r0)
    dsimp only [p0, r0, S] at hsplit2 hdiv ⊢
    linarith

/-! ## Section 2: Dicke States, Symmetric Subspace Projector & Observation 2 (pp. 2–3) -/

/-- Hamming weight (number of `1`s) of an `N`-qubit computational basis bitstring. -/
def hammingWeight {N : ℕ} (x : QubitBasis N) : ℕ :=
  (Finset.univ.filter (fun k : Fin N => x k = 1)).card

lemma hammingWeight_le {N : ℕ} (x : QubitBasis N) : hammingWeight x ≤ N := by
  unfold hammingWeight
  calc (Finset.univ.filter (fun k : Fin N => x k = 1)).card
      ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
    _ = N := by simp

lemma hammingWeight_comp_perm {N : ℕ} (x : QubitBasis N) (σ : Equiv.Perm (Fin N)) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  unfold hammingWeight
  refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
  · intro k hk; simpa using hk
  · intro k₁ _ k₂ _ h; exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ⁻¹ j, by simp [hj], σ.apply_symm_apply j⟩

/-- `N`-qubit symmetric Dicke state `|D_N^{(n)}⟩` with `n` excitations (p. 3):
normalized uniform superposition of all `C(N, n)` bitstrings of Hamming weight `n`. -/
noncomputable def dickeVec (N n : ℕ) : QubitBasis N → ℂ := fun x =>
  if hammingWeight x = n then (((Real.sqrt (N.choose n : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Rank-1 Dicke projector `|D_N^{(n)}⟩⟨D_N^{(n)}|`. -/
noncomputable def dickeProj (N n : ℕ) : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  Matrix.of fun x y => dickeVec N n x * star (dickeVec N n y)

/-- Symmetric subspace projector `P_s = ∑_{n=0}^N |D_N^{(n)}⟩⟨D_N^{(n)}|` (p. 3). -/
noncomputable def symSubspaceProj (N : ℕ) : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  ∑ n : Fin (N + 1), dickeProj N n.val

/-- Key group-theoretic identity: `P_s = ∑_{n=0}^N |D_N^{(n)}⟩⟨D_N^{(n)}| = (1 / N!) ∑_{σ ∈ S_N} Π_σ`. -/
theorem symSubspaceProj_eq_perm_avg (N : ℕ) :
    symSubspaceProj N = ((Nat.factorial N : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), permMatrix N σ := by
  ext x y
  simp only [symSubspaceProj, dickeProj, dickeVec, Matrix.sum_apply, Matrix.of_apply,
    Matrix.smul_apply, permMatrix, smul_eq_mul]
  -- Evaluate LHS: only `n = hammingWeight x` contributes if `hammingWeight x = hammingWeight y`:
  have hwx : hammingWeight x < N + 1 := Nat.lt_succ_of_le (hammingWeight_le x)
  have hlhs : ∑ n : Fin (N + 1),
      (if hammingWeight x = n.val then (((Real.sqrt (N.choose n.val : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
      star (if hammingWeight y = n.val then (((Real.sqrt (N.choose n.val : ℝ))⁻¹ : ℝ) : ℂ) else 0) =
      if hammingWeight x = hammingWeight y then (((N.choose (hammingWeight x) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single ⟨hammingWeight x, hwx⟩]
    · simp only [↓reduceIte]
      by_cases hxy : hammingWeight x = hammingWeight y
      · simp only [hxy, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · have hne : hammingWeight y ≠ hammingWeight x := Ne.symm hxy
        simp [hxy, hne]
    · intro n _ hn
      have hne : hammingWeight x ≠ n.val := fun h => hn (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs]
  -- Evaluate RHS: `(N!)⁻¹ * |{σ ∈ S_N | x ∘ σ = y}|`:
  have hrhs_card : (∑ σ : Equiv.Perm (Fin N), (if x ∘ σ = y then (1 : ℂ) else 0)) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => x ∘ σ = y)).card : ℂ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hrhs_card]
  by_cases hxy : hammingWeight x = hammingWeight y
  · simp only [hxy, ↓reduceIte]
    -- Count `{σ : Perm (Fin N) | x ∘ σ = y}` = `wt! * (N - wt)!`:
    have hcard0 : Fintype.card {k : Fin N // y k = 0} = Fintype.card {k : Fin N // x k = 0} := by
      have htot_y := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun k : Fin N => y k = 1)
      have htot_x := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun k : Fin N => x k = 1)
      have hneq1 : ∀ (z : QubitBasis N),
          Finset.univ.filter (fun k : Fin N => ¬ z k = 1) =
          Finset.univ.filter (fun k : Fin N => z k = 0) := fun z => by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hzk : z k = 0 ∨ z k = 1 := by generalize z k = b; fin_cases b <;> simp
        rcases hzk with h | h <;> simp [h]
      rw [hneq1 y] at htot_y; rw [hneq1 x] at htot_x
      simp only [Fintype.card_subtype]
      change (Finset.univ.filter (fun k : Fin N => y k = 0)).card =
        (Finset.univ.filter (fun k : Fin N => x k = 0)).card
      unfold hammingWeight at hxy
      omega
    have hcard1 : Fintype.card {k : Fin N // y k = 1} = Fintype.card {k : Fin N // x k = 1} := by
      simp only [Fintype.card_subtype]; exact hxy.symm
    have hcard_b : ∀ b : Fin 2, Fintype.card {k : Fin N // y k = b} = Fintype.card {k : Fin N // x k = b} := by
      intro b; fin_cases b
      · exact hcard0
      · exact hcard1
    -- Construct a single `σ₀` with `x ∘ σ₀ = y`, then count the stabilizer `{τ | x ∘ τ = x}`:
    let eSig : ∀ z : QubitBasis N, Fin N ≃ Σ b : Fin 2, {k : Fin N // z k = b} := fun z =>
      { toFun := fun k => ⟨z k, ⟨k, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, ⟨_, hk⟩⟩ => by subst hk; rfl }
    let hequiv : ∀ b : Fin 2, {k : Fin N // y k = b} ≃ {k : Fin N // x k = b} :=
      fun b => Fintype.equivOfCardEq (hcard_b b)
    let σ₀ : Equiv.Perm (Fin N) := ((eSig y).trans (Equiv.sigmaCongrRight hequiv)).trans (eSig x).symm
    have hσ₀ : x ∘ σ₀ = y := funext fun k => (hequiv (y k) ⟨k, rfl⟩).2
    have hbij : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => x ∘ σ = y)).card =
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => x ∘ τ = x)).card := by
      refine Finset.card_bij (fun σ _ => σ * σ₀⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext k
        have h1 : x (σ (σ₀⁻¹ k)) = y (σ₀⁻¹ k) := congrFun hσ (σ₀⁻¹ k)
        have h2 : x (σ₀ (σ₀⁻¹ k)) = y (σ₀⁻¹ k) := congrFun hσ₀ (σ₀⁻¹ k)
        simp only [Function.comp_apply, Equiv.Perm.mul_apply]; rw [h1, ← h2]; simp
      · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        refine ⟨τ * σ₀, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext k
        have h1 : x (τ (σ₀ k)) = x (σ₀ k) := congrFun hτ (σ₀ k)
        have h2 : x (σ₀ k) = y k := congrFun hσ₀ k
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, h1, h2]
    let Stab := {τ : Equiv.Perm (Fin N) // x ∘ τ = x}
    let ProdP := ∀ b : Fin 2, Equiv.Perm {k : Fin N // x k = b}
    let φ : Stab ≃ ProdP :=
      { toFun := fun ⟨τ, hτ⟩ b =>
          { toFun := fun ⟨k, hk⟩ => ⟨τ k, by rw [← hk]; exact congrFun hτ k⟩
            invFun := fun ⟨k, hk⟩ => ⟨τ⁻¹ k, by
              have h1 : x (τ (τ⁻¹ k)) = x (τ⁻¹ k) := congrFun hτ (τ⁻¹ k)
              have h2 : τ (τ⁻¹ k) = k := τ.apply_symm_apply k
              rw [h2] at h1; rw [← h1, hk]⟩
            left_inv := fun ⟨k, _⟩ => Subtype.ext (τ.symm_apply_apply k)
            right_inv := fun ⟨k, _⟩ => Subtype.ext (τ.apply_symm_apply k) }
        invFun := fun g =>
          ⟨((eSig x).trans (Equiv.sigmaCongrRight g)).trans (eSig x).symm,
            funext fun k => (g (x k) ⟨k, rfl⟩).2⟩
        left_inv := fun ⟨τ, _⟩ => Subtype.ext (Equiv.ext fun _ => rfl)
        right_inv := fun g => funext fun b => Equiv.ext fun ⟨k, hk⟩ => by subst hk; rfl }
    have hstab_card : (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => x ∘ τ = x)).card =
        Nat.factorial (N - hammingWeight x) * Nat.factorial (hammingWeight x) := by
      have hc : (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => x ∘ τ = x)).card =
          Fintype.card ProdP := by rw [← Fintype.card_subtype]; exact Fintype.card_congr φ
      rw [hc]
      simp only [ProdP, Fintype.card_pi, Fintype.card_perm, Fintype.card_subtype, Fin.prod_univ_two]
      have h0card : (Finset.univ.filter (fun k : Fin N => x k = 0)).card = N - hammingWeight x := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun k : Fin N => x k = 1)
        have hneq1 : Finset.univ.filter (fun k : Fin N => ¬ x k = 1) =
            Finset.univ.filter (fun k : Fin N => x k = 0) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hxk : x k = 0 ∨ x k = 1 := by generalize x k = b; fin_cases b <;> simp
          rcases hxk with h | h <;> simp [h]
        rw [hneq1, Finset.card_univ, Fintype.card_fin] at htot
        unfold hammingWeight; omega
      rw [h0card]; rfl
    rw [hbij, hstab_card, ← hxy]
    have hch := Nat.choose_mul_factorial_mul_factorial (hammingWeight_le x)
    have hchC : (N.choose (hammingWeight x) : ℂ) * (Nat.factorial (hammingWeight x) : ℂ) *
        (Nat.factorial (N - hammingWeight x) : ℂ) = (Nat.factorial N : ℂ) := by exact_mod_cast hch
    have hfac_ne : (Nat.factorial N : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    have hch_ne : (N.choose (hammingWeight x) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (hammingWeight_le x)).ne'
    push_cast
    field_simp [hfac_ne, hch_ne]
    linear_combination hchC.symm
  · simp only [hxy, ↓reduceIte]
    have hempty : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => x ∘ σ = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hEq
      apply hxy
      rw [← hEq, hammingWeight_comp_perm]
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- **Observation 2 (pp. 2–3 of arXiv:1005.3313v4)**:
For every `N` and every `N`-qubit density matrix `ρ` (`ρ ≥ 0`, `Tr ρ = 1`), the symmetric
subspace projector `P_s = ∑_{n=0}^N |D_N^{(n)}⟩⟨D_N^{(n)}|` satisfies:
1. `P_sᴴ = P_s`, `P_s * P_s = P_s`, and `P_s * Π_σ = Π_σ * P_s = P_s` for all `σ ∈ S_N`;
2. `P_s * ρ_PI * P_s = P_s * ρ * P_s` and `ρ_PI = P_s * ρ * P_s + (1 - P_s) * ρ_PI * (1 - P_s)`;
3. **Observation 2 lower bound**: `F(ρ, ρ_PI) ≥ ⟨P_s⟩_ρ² = (Tr(P_s ρ).re)²`. -/
theorem observation2_fidelity_lower_bound (N : ℕ)
    {ρ : Matrix (QubitBasis N) (QubitBasis N) ℂ} (hρ : ρ.PosSemidef) :
    let Ps := symSubspaceProj N
    let ρPI := symmetrizePI N ρ
    have hρPI : ρPI.PosSemidef := (symmetrizePI_properties N ρ).2.2.1 hρ
    Psᴴ = Ps ∧ Ps * Ps = Ps ∧
    (∀ σ : Equiv.Perm (Fin N), Ps * permMatrix N σ = Ps ∧ permMatrix N σ * Ps = Ps) ∧
    Ps * ρPI * Ps = Ps * ρ * Ps ∧
    ((Ps * ρ).trace.re) ^ 2 ≤ uhlmannFidelitySq hρ hρPI := by
  intro Ps ρPI hρPI
  have hfac_ne : (Nat.factorial N : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hPs_avg : Ps = ((Nat.factorial N : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), permMatrix N σ :=
    symSubspaceProj_eq_perm_avg N
  have hPs_herm : Psᴴ = Ps := by
    rw [hPs_avg, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hinv : star ((Nat.factorial N : ℂ)⁻¹) = (Nat.factorial N : ℂ)⁻¹ := by simp
    rw [hinv]
    congr 1
    simp_rw [permMatrix_conjTranspose]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N))) (fun σ => permMatrix N σ)
  have hPs_perm : ∀ τ : Equiv.Perm (Fin N), Ps * permMatrix N τ = Ps ∧ permMatrix N τ * Ps = Ps := by
    intro τ
    constructor
    · rw [hPs_avg, Matrix.smul_mul, Matrix.sum_mul]
      congr 1
      simp_rw [permMatrix_mul]
      exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => permMatrix N σ)
    · rw [hPs_avg, Matrix.mul_smul, Matrix.mul_sum]
      congr 1
      simp_rw [permMatrix_mul]
      exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => permMatrix N σ)
  have hPs_sq : Ps * Ps = Ps := by
    conv_lhs => rhs; rw [hPs_avg]
    rw [Matrix.mul_smul, Matrix.mul_sum]
    simp_rw [(hPs_perm _).1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      Fintype.card_perm, Fintype.card_fin, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]
  have hblock : Ps * ρPI * Ps = Ps * ρ * Ps := by
    dsimp only [ρPI]; unfold symmetrizePI
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin N),
        Ps * (permMatrix N σ * ρ * (permMatrix N σ)ᴴ) * Ps = Ps * ρ * Ps := fun σ => by
      calc Ps * (permMatrix N σ * ρ * (permMatrix N σ)ᴴ) * Ps
          = (Ps * permMatrix N σ) * ρ * (permMatrix N σ⁻¹ * Ps) := by
            rw [permMatrix_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = Ps * ρ * Ps := by rw [(hPs_perm σ).1, (hPs_perm σ⁻¹).2]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      Fintype.card_perm, Fintype.card_fin, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]
  refine ⟨hPs_herm, hPs_sq, hPs_perm, hblock, ?_⟩
  -- Cleanly deduce `ρPI = Ps * ρ * Ps + (1 - Ps) * ρPI * (1 - Ps)` and apply `trace_sqrt_sum_sq_ge`!
  have hcomm_clean : Ps * ρPI = ρPI * Ps := by
    have hcomm_perm : ∀ σ : Equiv.Perm (Fin N), permMatrix N σ * ρPI = ρPI * permMatrix N σ := by
      intro σ
      have hinv := (symmetrizePI_properties N ρ).1 σ
      calc permMatrix N σ * ρPI = (permMatrix N σ * ρPI * (permMatrix N σ)ᴴ) * permMatrix N σ := by
            rw [Matrix.mul_assoc, permMatrix_conjTranspose_mul, Matrix.mul_one]
        _ = ρPI * permMatrix N σ := by rw [hinv]
    rw [hPs_avg, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => hcomm_perm σ
  have hdecomp : ρPI = Ps * ρ * Ps + (1 - Ps) * ρPI * (1 - Ps) := by
    have h1 : Ps * ρPI * (1 - Ps) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hcomm_clean, Matrix.mul_assoc, hPs_sq, sub_self]
    have h2 : (1 - Ps) * ρPI * Ps = 0 := by
      calc (1 - Ps) * ρPI * Ps
          = ρPI * Ps - Ps * ρPI * Ps := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
        _ = Ps * ρPI - Ps * (Ps * ρPI) := by rw [← hcomm_clean, Matrix.mul_assoc, ← hcomm_clean]
        _ = 0 := by rw [← Matrix.mul_assoc, hPs_sq, sub_self]
    calc ρPI = (Ps + (1 - Ps)) * ρPI * (Ps + (1 - Ps)) := by simp
      _ = Ps * ρPI * Ps + Ps * ρPI * (1 - Ps) + (1 - Ps) * ρPI * Ps + (1 - Ps) * ρPI * (1 - Ps) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = Ps * ρ * Ps + (1 - Ps) * ρPI * (1 - Ps) := by
          rw [hblock, h1, h2, add_zero, add_zero]
  -- Apply `trace_sqrt_sum_sq_ge` to the 2-term decomposition `B 0 = √ρ (Ps ρ Ps) √ρ`, `B 1 = √ρ ((1-Ps) ρPI (1-Ps)) √ρ`:
  let B : Fin 2 → Matrix (QubitBasis N) (QubitBasis N) ℂ :=
    ![psdSqrt hρ * (Ps * ρ * Ps) * psdSqrt hρ,
      psdSqrt hρ * ((1 - Ps) * ρPI * (1 - Ps)) * psdSqrt hρ]
  have hB : ∀ r : Fin 2, (B r).PosSemidef := by
    intro r; fin_cases r
    · have h0 : (Ps * ρ * Ps).PosSemidef := by
        have := hρ.conjTranspose_mul_mul_same Ps
        rw [hPs_herm] at this; simpa only [Matrix.mul_assoc] using this
      exact sqrt_sandwich_posSemidef hρ h0
    · have h1 : ((1 - Ps) * ρPI * (1 - Ps)).PosSemidef := by
        have := hρPI.conjTranspose_mul_mul_same (1 - Ps)
        have hh : (1 - Ps)ᴴ = 1 - Ps := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPs_herm]
        rw [hh] at this; simpa only [Matrix.mul_assoc] using this
      exact sqrt_sandwich_posSemidef hρ h1
  have hsum_eq : ∑ r : Fin 2, B r = psdSqrt hρ * ρPI * psdSqrt hρ := by
    rw [Fin.sum_univ_two]
    dsimp only [B, Matrix.cons_val_zero, Matrix.cons_val_one]
    conv_rhs => rw [hdecomp]
    rw [Matrix.mul_add, Matrix.add_mul]
  have hsuper := trace_sqrt_sum_sq_ge B hB
  have hB0_tr : (psdSqrt (hB 0)).trace.re = (Ps * ρ).trace.re := by
    have hPs_psd : Ps.PosSemidef := by
      have h1 : Ps = Psᴴ * Ps := by rw [hPs_herm, hPs_sq]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self Ps
    let X := psdSqrt hρ * Ps * psdSqrt hρ
    have hX_psd : X.PosSemidef := sqrt_sandwich_posSemidef hρ hPs_psd
    have hX_sq : X * X = B 0 := by
      dsimp only [X, B, Matrix.cons_val_zero]
      calc (psdSqrt hρ * Ps * psdSqrt hρ) * (psdSqrt hρ * Ps * psdSqrt hρ)
          = psdSqrt hρ * Ps * (psdSqrt hρ * psdSqrt hρ) * Ps * psdSqrt hρ := by simp only [Matrix.mul_assoc]
        _ = psdSqrt hρ * (Ps * ρ * Ps) * psdSqrt hρ := by rw [psdSqrt_mul_self hρ]; simp only [Matrix.mul_assoc]
    have htr := trace_eq_of_posSemidef_sq_eq (psdSqrt_posSemidef (hB 0)) hX_psd
      (by rw [psdSqrt_mul_self]; exact hX_sq.symm)
    have hcyc : X.trace = (Ps * ρ).trace := by
      dsimp only [X]
      rw [Matrix.trace_mul_cycle, psdSqrt_mul_self hρ, Matrix.trace_mul_comm]
    rw [congrArg Complex.re htr, hcyc]
  have hBsum : (∑ r : Fin 2, B r).PosSemidef :=
    Finset.sum_induction B (fun (M : Matrix (QubitBasis N) (QubitBasis N) ℂ) => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun r _ => hB r)
  have hsum_tr : (psdSqrt hBsum).trace = (psdSqrt (sqrt_sandwich_posSemidef hρ hρPI)).trace := by
    refine trace_eq_of_posSemidef_sq_eq (psdSqrt_posSemidef _) (psdSqrt_posSemidef _) ?_
    rw [psdSqrt_mul_self, psdSqrt_mul_self, hsum_eq]
  have hsuper' : ((psdSqrt (hB 0)).trace.re) ^ 2 + ((psdSqrt (hB 1)).trace.re) ^ 2 ≤
      ((psdSqrt (sqrt_sandwich_posSemidef hρ hρPI)).trace.re) ^ 2 := by
    dsimp only at hsuper
    rw [Fin.sum_univ_two, congrArg Complex.re hsum_tr] at hsuper
    exact hsuper
  rw [hB0_tr] at hsuper'
  unfold uhlmannFidelitySq
  nlinarith only [hsuper', sq_nonneg (psdSqrt (hB 1)).trace.re]

/-! ## Section 3: Fuchs–van de Graaf & Information-Loss Bounds (Eqs. S24–S26, p. 7) -/

/-- Polar unitary factorization: for any `K : Matrix ι ι ℂ`, there exists a unitary matrix `U`
(`U * Uᴴ = 1`, `Uᴴ * U = 1`) such that `K * U = psdSqrt (K * Kᴴ)`. -/
private lemma exists_polar_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) :
    have hKK : (K * Kᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Kᴴ
    ∃ U : Matrix ι ι ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ K * U = psdSqrt hKK := by
  intro hKK
  let V : Matrix ι ι ℂ := (hKK.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hKK.isHermitian.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := hKK.eigenvalues_nonneg
  have hV'V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hKK.isHermitian.eigenvectorUnitary.2
  have hVV' : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hKK.isHermitian.eigenvectorUnitary.2
  have hKK_spec : K * Kᴴ = V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hKK.isHermitian.spectral_theorem
  -- Orthonormal family `w_i = (1 / √ev_i) • (Kᴴ *ᵥ v_i)` on `S = {i | 0 < ev i}` in `EuclideanSpace ℂ ι`:
  let s : Set ι := {i | 0 < ev i}
  let vcol : ι → ι → ℂ := fun i r => V r i
  let wvec : ι → EuclideanSpace ℂ ι := fun i =>
    WithLp.toLp 2 (fun r => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ) * (Kᴴ *ᵥ vcol i) r)
  have hV_gram : ∀ i j : ι, star (vcol i) ⬝ᵥ vcol j = if i = j then 1 else 0 := fun i j => by
    have h1 := congrFun (congrFun hV'V i) j
    simpa [vcol, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  have hKK_v : ∀ i : ι, (K * Kᴴ) *ᵥ vcol i = (ev i : ℂ) • vcol i := fun i => by
    ext r
    have h1 : ((K * Kᴴ) * V) r i = (V * Matrix.diagonal (fun j => (ev j : ℂ))) r i := by
      have hmul : (K * Kᴴ) * V = V * Matrix.diagonal (fun j => (ev j : ℂ)) := by
        calc (K * Kᴴ) * V = V * Matrix.diagonal (fun j => (ev j : ℂ)) * (Vᴴ * V) := by
              rw [hKK_spec]; simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun j => (ev j : ℂ)) := by rw [hV'V, Matrix.mul_one]
      exact congrFun (congrFun hmul r) i
    rw [Matrix.mul_diagonal] at h1
    simpa [vcol, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using h1
  have hw_ortho : Orthonormal ℂ (s.domRestrict wvec) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct (WithLp.ofLp (wvec j)) (star (WithLp.ofLp (wvec i))) = _
    rw [dotProduct_comm]
    have hinner' : star (WithLp.ofLp (wvec i)) ⬝ᵥ WithLp.ofLp (wvec j) =
        (((Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) *
          (star (vcol i) ⬝ᵥ ((K * Kᴴ) *ᵥ vcol j)) := by
      dsimp only [wvec]
      have hpull : ∀ (a b : ℂ) (x y : ι → ℂ),
          star (fun r => a * x r) ⬝ᵥ (fun r => b * y r) = star a * b * (star x ⬝ᵥ y) := by
        intro a b x y
        simp only [dotProduct, Pi.star_apply, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hpull]
      have hstar : star (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) := by
        simp
      rw [hstar]
      congr 1
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    rw [hinner', hKK_v j, dotProduct_smul, smul_eq_mul, hV_gram i j]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < ev i := hi
      have hne : Real.sqrt (ev i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      simp only [↓reduceIte, mul_one]
      have hR : (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹ * ev i = 1 := by
        calc (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹ * ev i
            = (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i) * Real.sqrt (ev i)) := by
              rw [Real.mul_self_sqrt (le_of_lt hpos)]
          _ = 1 := by field_simp [hne]
      exact_mod_cast hR
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      simp [hij, hne]
  have hfinrank : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι :=
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun ι ℂ).toBasis
  obtain ⟨b, hb⟩ := hw_ortho.exists_orthonormalBasis_extension_of_card_eq hfinrank
  let W : Matrix ι ι ℂ := Matrix.of fun r i => WithLp.ofLp (b i) r
  have hW'W : Wᴴ * W = 1 := by
    ext i j
    have h1 := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa [W, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW'W
  let U : Matrix ι ι ℂ := W * Vᴴ
  have hUU' : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc W, hV'V, Matrix.mul_one, hWW']
  have hU'U : Uᴴ * U = 1 := mul_eq_one_comm.mp hUU'
  refine ⟨U, hUU', hU'U, ?_⟩
  -- Verify `K * U = psdSqrt hKK` by checking `(K * U) * V = (psdSqrt hKK) * V` (i.e. on columns `vcol i`):
  have hKV : K * W = V * Matrix.diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) := by
    -- Equivalent to `Vᴴ * K * W = diag(√ev)`:
    have hV'KW : Vᴴ * (K * W) = Matrix.diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) := by
      ext j i
      have hentry : (Vᴴ * (K * W)) j i = star (Kᴴ *ᵥ vcol j) ⬝ᵥ WithLp.ofLp (b i) := by
        rw [← Matrix.mul_assoc, Matrix.mul_apply]
        simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
          vcol, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star]
        conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
        conv_rhs => arg 2; ext k; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hentry]
      by_cases hj : 0 < ev j
      · have hKj : Kᴴ *ᵥ vcol j = ((Real.sqrt (ev j) : ℝ) : ℂ) • WithLp.ofLp (b j) := by
          have hbj : b j = wvec j := hb j hj
          rw [hbj]; ext r
          dsimp only [wvec, Pi.smul_apply, smul_eq_mul]
          have hne : Real.sqrt (ev j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hj)
          have h1 : ((Real.sqrt (ev j) : ℝ) : ℂ) * (((Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one]
          rw [← mul_assoc, h1, one_mul]
        rw [hKj]
        have hpull : star (((Real.sqrt (ev j) : ℝ) : ℂ) • WithLp.ofLp (b j)) ⬝ᵥ WithLp.ofLp (b i) =
            ((Real.sqrt (ev j) : ℝ) : ℂ) * (star (WithLp.ofLp (b j)) ⬝ᵥ WithLp.ofLp (b i)) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
            Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hpull]
        have horth := orthonormal_iff_ite.mp b.orthonormal j i
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
        rw [horth]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      · have hev0 : ev j = 0 := le_antisymm (not_lt.mp hj) (hev_nn j)
        -- `‖Kᴴ *ᵥ vcol j‖² = ⟨vcol j, K Kᴴ vcol j⟩ = ev j = 0`, so `Kᴴ *ᵥ vcol j = 0`:
        have hKj0 : Kᴴ *ᵥ vcol j = 0 := by
          have hnorm0 : ∑ r : ι, Complex.normSq ((Kᴴ *ᵥ vcol j) r) = 0 := by
            have h1 : star (Kᴴ *ᵥ vcol j) ⬝ᵥ (Kᴴ *ᵥ vcol j) = (ev j : ℂ) := by
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
                hKK_v j, dotProduct_smul, smul_eq_mul, hV_gram j j]
              simp
            have hre := congrArg Complex.re h1
            rw [hev0, Complex.ofReal_zero, Complex.zero_re] at hre
            rw [← hre]
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          funext r
          have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
            hnorm0 r (Finset.mem_univ r)
          exact Complex.normSq_eq_zero.mp hr0
        rw [hKj0, star_zero, zero_dotProduct]
        by_cases hji : j = i
        · subst hji; simp [hev0]
        · simp [hji]
    calc K * W = (V * Vᴴ) * (K * W) := by rw [hVV', Matrix.one_mul]
      _ = V * (Vᴴ * (K * W)) := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)) := by rw [hV'KW]
  calc K * U = (K * W) * Vᴴ := by dsimp only [U]; rw [Matrix.mul_assoc]
    _ = psdSqrt hKK := by rw [hKV]; rfl

/-- **Eqs. (S24)–(S26) (p. 7 of arXiv:1005.3313v4 — Fuchs–van de Graaf & Information-Loss Bounds)**:
For any finite-dimensional density matrices `ρ, σ` (`ρ, σ ≥ 0`, `Tr ρ = Tr σ = 1`):
1. **Eq. (S25) (Fuchs–van de Graaf)**: `(1 / 2) * traceNorm (ρ - σ) ≤ √(1 - F(ρ, σ))`;
2. **Eq. (S26)**: For any orthogonal projector `P` (`Pᴴ = P`, `P² = P`),
   `|Tr(P ρ).re - Tr(P σ).re| ≤ (1 / 2) * traceNorm (ρ - σ)`;
3. **Eq. (S24)**: On `N` qubits, for any unit pure state `|Ψ⟩` (`∑ |Ψ_x|² = 1`),
   `|⟨Ψ|ρ|Ψ⟩ - ⟨Ψ|ρ_PI|Ψ⟩| ≤ √(1 - F(ρ, ρ_PI))`. -/
theorem fuchs_van_de_graaf_and_eqS24_S26 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hσ : σ.PosSemidef) (hσtr : σ.trace = 1) :
    have hdiff : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
    ((1 / 2 : ℝ) * traceNorm hdiff ≤ Real.sqrt (1 - uhlmannFidelitySq hρ hσ)) ∧
    (∀ P : Matrix ι ι ℂ, Pᴴ = P → P * P = P →
      |(P * ρ).trace.re - (P * σ).trace.re| ≤ (1 / 2 : ℝ) * traceNorm hdiff) ∧
    (∀ ψ : ι → ℂ, (∑ x : ι, Complex.normSq (ψ x) = 1) →
      let Pψ : Matrix ι ι ℂ := Matrix.of fun x y => ψ x * star (ψ y)
      |(Pψ * ρ).trace.re - (Pψ * σ).trace.re| ≤ Real.sqrt (1 - uhlmannFidelitySq hρ hσ)) := by
  intro hdiff
  -- Part 1: Eq. (S25) Fuchs–van de Graaf via polar unitary `U` and Hilbert–Schmidt Cauchy–Schwarz:
  have hS25 : (1 / 2 : ℝ) * traceNorm hdiff ≤ Real.sqrt (1 - uhlmannFidelitySq hρ hσ) := by
    let A := psdSqrt hρ
    let B := psdSqrt hσ
    let K := A * B
    have hKK : K * Kᴴ = A * σ * A := by
      dsimp only [K]
      rw [Matrix.conjTranspose_mul, psdSqrt_herm hσ, psdSqrt_herm hρ, Matrix.mul_assoc,
        ← Matrix.mul_assoc B B, psdSqrt_mul_self hσ, ← Matrix.mul_assoc]
    obtain ⟨U, hUU', hU'U, hKU⟩ := exists_polar_unitary K
    have htr_KU : (K * U).trace.re = (psdSqrt (sqrt_sandwich_posSemidef hρ hσ)).trace.re := by
      rw [hKU]
      have hKK_psd : (K * Kᴴ).PosSemidef := by
        simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Kᴴ
      have htr := trace_eq_of_posSemidef_sq_eq (psdSqrt_posSemidef hKK_psd)
        (psdSqrt_posSemidef (sqrt_sandwich_posSemidef hρ hσ))
        (by rw [psdSqrt_mul_self, psdSqrt_mul_self, hKK])
      exact congrArg Complex.re htr
    -- Set `X = A - B * U` and `Y = A + B * U`; then `X * Yᴴ + Y * Xᴴ = 2 (ρ - σ)`!
    let X : Matrix ι ι ℂ := A - B * U
    let Y : Matrix ι ι ℂ := A + B * U
    have hXh : Xᴴ = A - Uᴴ * B := by
      dsimp only [X]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        psdSqrt_herm hρ, psdSqrt_herm hσ]
    have hYh : Yᴴ = A + Uᴴ * B := by
      dsimp only [Y]; rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        psdSqrt_herm hρ, psdSqrt_herm hσ]
    have hBUUB : B * U * (Uᴴ * B) = σ := by
      calc B * U * (Uᴴ * B) = B * (U * Uᴴ) * B := by simp only [Matrix.mul_assoc]
        _ = B * B := by rw [hUU', Matrix.mul_one]
        _ = σ := psdSqrt_mul_self hσ
    have hAA : A * A = ρ := psdSqrt_mul_self hρ
    have hXY : X * Yᴴ + Y * Xᴴ = (2 : ℂ) • (ρ - σ) := by
      rw [hXh, hYh]
      dsimp only [X, Y]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, hBUUB, hAA]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    -- Compute HS norms squared `‖X‖₂² = 2 - 2 √F` and `‖Y‖₂² = 2 + 2 √F`:
    let sqrtF : ℝ := (psdSqrt (sqrt_sandwich_posSemidef hρ hσ)).trace.re
    have hhs_norm : ∀ M : Matrix ι ι ℂ,
        (M * Mᴴ).trace.re = ∑ i : ι, ∑ j : ι, Complex.normSq (M i j) := fun M => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hBUA_tr : (B * U * A).trace.re = sqrtF := by
      have hcyc : (B * U * A).trace = (K * U).trace := by
        dsimp only [K]
        rw [Matrix.trace_mul_comm (B * U) A, ← Matrix.mul_assoc]
      rw [hcyc, htr_KU]
    have hAUB_tr : (A * (Uᴴ * B)).trace.re = sqrtF := by
      have hconj : (A * (Uᴴ * B))ᴴ = B * U * A := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          psdSqrt_herm hρ, psdSqrt_herm hσ, Matrix.mul_assoc]
      have htrc : (B * U * A).trace = star (A * (Uᴴ * B)).trace := by
        rw [← hconj, Matrix.trace_conjTranspose]
      have hre := congrArg Complex.re htrc
      rw [Complex.star_def, Complex.conj_re] at hre
      rw [← hre, hBUA_tr]
    have hX_norm : (X * Xᴴ).trace.re = 2 - 2 * sqrtF := by
      rw [hXh]; dsimp only [X]
      simp only [Matrix.sub_mul, Matrix.mul_sub, hAA, hBUUB, Matrix.trace_sub, Complex.sub_re,
        hρtr, hσtr, Complex.one_re, hAUB_tr, hBUA_tr]
      ring
    have hY_norm : (Y * Yᴴ).trace.re = 2 + 2 * sqrtF := by
      rw [hYh]; dsimp only [Y]
      simp only [Matrix.add_mul, Matrix.mul_add, hAA, hBUUB, Matrix.trace_add, Complex.add_re,
        hρtr, hσtr, Complex.one_re, hAUB_tr, hBUA_tr]
      ring
    have hX_nn : 0 ≤ (X * Xᴴ).trace.re := by
      rw [hhs_norm]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hY_nn : 0 ≤ (Y * Yᴴ).trace.re := by
      rw [hhs_norm]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    -- Spectral sign unitary `W` for `ρ - σ`:
    let V : Matrix ι ι ℂ := (hdiff.eigenvectorUnitary : Matrix ι ι ℂ)
    let μ : ι → ℝ := hdiff.eigenvalues
    have hV'V : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hdiff.eigenvectorUnitary.2
    have hVV' : V * Vᴴ = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hdiff.eigenvectorUnitary.2
    have hdiff_spec : ρ - σ = V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ := by
      simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hdiff.spectral_theorem
    let sgn : ι → ℂ := fun i => if 0 ≤ μ i then 1 else -1
    let W : Matrix ι ι ℂ := V * Matrix.diagonal sgn * Vᴴ
    have hW'W : Wᴴ * W = 1 := by
      have hWh : Wᴴ = W := by
        dsimp only [W]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Pi.star_apply, sgn]
          split_ifs <;> simp
        · simp [Matrix.diagonal_apply_ne _ hij]
      rw [hWh]
      dsimp only [W]
      calc V * Matrix.diagonal sgn * Vᴴ * (V * Matrix.diagonal sgn * Vᴴ)
          = V * Matrix.diagonal sgn * (Vᴴ * V) * Matrix.diagonal sgn * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal sgn * Matrix.diagonal sgn) * Vᴴ := by
            rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V * 1 * Vᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, sgn]
              split_ifs <;> ring
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        _ = 1 := by rw [Matrix.mul_one, hVV']
    have hW_tr : (W * (ρ - σ)).trace.re = traceNorm hdiff := by
      have hmul : W * (ρ - σ) = V * Matrix.diagonal (fun i => sgn i * (μ i : ℂ)) * Vᴴ := by
        dsimp only [W]
        conv_lhs => rhs; rw [hdiff_spec]
        calc V * Matrix.diagonal sgn * Vᴴ * (V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ)
            = V * Matrix.diagonal sgn * (Vᴴ * V) * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ := by
              simp only [Matrix.mul_assoc]
          _ = V * (Matrix.diagonal sgn * Matrix.diagonal (fun i => (μ i : ℂ))) * Vᴴ := by
              rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun i => sgn i * (μ i : ℂ)) * Vᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
      rw [hmul, Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      unfold traceNorm
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [sgn, μ]
      by_cases hμ : 0 ≤ hdiff.eigenvalues i
      · simp only [hμ, ↓reduceIte, one_mul, Complex.ofReal_re, abs_of_nonneg hμ]
      · simp only [hμ, ↓reduceIte, neg_one_mul, Complex.neg_re, Complex.ofReal_re,
          abs_of_neg (not_le.mp hμ)]
    -- Hilbert–Schmidt Cauchy–Schwarz: `(M * Nᴴ).trace.re ≤ √((M * Mᴴ).trace.re * (N * Nᴴ).trace.re)`:
    have hhs_cs : ∀ M N : Matrix ι ι ℂ,
        (M * Nᴴ).trace.re ≤ Real.sqrt ((M * Mᴴ).trace.re * (N * Nᴴ).trace.re) := fun M N => by
      have hle_sum : (M * Nᴴ).trace.re ≤ ∑ p : ι × ι, ‖M p.1 p.2‖ * ‖N p.1 p.2‖ := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc (M i j * star (N i j)).re ≤ ‖M i j * star (N i j)‖ := Complex.re_le_norm _
          _ = ‖M i j‖ * ‖N i j‖ := by rw [norm_mul, norm_star]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
        (fun p => ‖M p.1 p.2‖) (fun p => ‖N p.1 p.2‖)
      have hMnorm : ∑ p : ι × ι, ‖M p.1 p.2‖ ^ 2 = (M * Mᴴ).trace.re := by
        rw [hhs_norm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [← Complex.normSq_eq_norm_sq]
      have hNnorm : ∑ p : ι × ι, ‖N p.1 p.2‖ ^ 2 = (N * Nᴴ).trace.re := by
        rw [hhs_norm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [← Complex.normSq_eq_norm_sq]
      rw [hMnorm, hNnorm] at hsq
      exact le_trans hle_sum (Real.le_sqrt_of_sq_le hsq)
    have hW_iso : ∀ M : Matrix ι ι ℂ, ((W * M) * (W * M)ᴴ).trace.re = (M * Mᴴ).trace.re := fun M => by
      have h1 : ((W * M) * (W * M)ᴴ).trace = (M * Mᴴ).trace := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm (W * M * Mᴴ) Wᴴ,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW'W, Matrix.one_mul]
      exact congrArg Complex.re h1
    have h2tr : 2 * traceNorm hdiff = ((W * X) * Yᴴ).trace.re + ((W * Y) * Xᴴ).trace.re := by
      have h1 : ((2 : ℂ) • (W * (ρ - σ))).trace.re = 2 * traceNorm hdiff := by
        rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, hW_tr]
      rw [← h1]
      have h2 : (2 : ℂ) • (W * (ρ - σ)) = (W * X) * Yᴴ + (W * Y) * Xᴴ := by
        rw [← Matrix.mul_smul, ← hXY, Matrix.mul_add]; simp only [Matrix.mul_assoc]
      rw [h2, Matrix.trace_add, Complex.add_re]
    have hcs1 := hhs_cs (W * X) Y
    have hcs2 := hhs_cs (W * Y) X
    rw [hW_iso X] at hcs1
    rw [hW_iso Y] at hcs2
    have hprod : (X * Xᴴ).trace.re * (Y * Yᴴ).trace.re = 4 * (1 - uhlmannFidelitySq hρ hσ) := by
      rw [hX_norm, hY_norm]; unfold uhlmannFidelitySq; dsimp only [sqrtF]; ring
    have hprod2 : (Y * Yᴴ).trace.re * (X * Xᴴ).trace.re = 4 * (1 - uhlmannFidelitySq hρ hσ) := by
      rw [mul_comm, hprod]
    rw [hprod] at hcs1
    rw [hprod2] at hcs2
    have hsqrt4 : Real.sqrt (4 * (1 - uhlmannFidelitySq hρ hσ)) =
        2 * Real.sqrt (1 - uhlmannFidelitySq hρ hσ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    rw [hsqrt4] at hcs1 hcs2
    linarith [h2tr, hcs1, hcs2]
  -- Part 2: Eq. (S26) via Jordan decomposition `ρ - σ = Δ₊ - Δ₋`:
  have hS26 : ∀ P : Matrix ι ι ℂ, Pᴴ = P → P * P = P →
      |(P * ρ).trace.re - (P * σ).trace.re| ≤ (1 / 2 : ℝ) * traceNorm hdiff := by
    intro P hPh hP2
    let V : Matrix ι ι ℂ := (hdiff.eigenvectorUnitary : Matrix ι ι ℂ)
    let μ : ι → ℝ := hdiff.eigenvalues
    have hV'V : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hdiff.eigenvectorUnitary.2
    have hdiff_spec : ρ - σ = V * Matrix.diagonal (fun i => (μ i : ℂ)) * Vᴴ := by
      simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hdiff.spectral_theorem
    let Δp : Matrix ι ι ℂ := V * Matrix.diagonal (fun i => ((max (μ i) 0 : ℝ) : ℂ)) * Vᴴ
    let Δm : Matrix ι ι ℂ := V * Matrix.diagonal (fun i => ((max (-μ i) 0 : ℝ) : ℂ)) * Vᴴ
    have hΔp_psd : Δp.PosSemidef := by
      have hd : (Matrix.diagonal (fun i => ((max (μ i) 0 : ℝ) : ℂ))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.le_def.mpr ⟨le_max_right _ _, rfl⟩
      simpa [Δp, Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same V
    have hΔm_psd : Δm.PosSemidef := by
      have hd : (Matrix.diagonal (fun i => ((max (-μ i) 0 : ℝ) : ℂ))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.le_def.mpr ⟨le_max_right _ _, rfl⟩
      simpa [Δm, Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same V
    have hjordan : ρ - σ = Δp - Δm := by
      rw [hdiff_spec]
      dsimp only [Δp, Δm]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub]
        congr 1
        by_cases h : 0 ≤ μ i
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
      · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]
    have hΔp_tr : Δp.trace.re = ∑ i : ι, max (μ i) 0 := by
      dsimp only [Δp]
      rw [Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    have hΔm_tr : Δm.trace.re = ∑ i : ι, max (-μ i) 0 := by
      dsimp only [Δm]
      rw [Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    have htr_sub : Δp.trace.re - Δm.trace.re = 0 := by
      have h1 := congrArg (fun M => M.trace.re) hjordan
      rw [Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re, hρtr, hσtr, sub_self] at h1
      exact h1.symm
    have htr_add : Δp.trace.re + Δm.trace.re = traceNorm hdiff := by
      rw [hΔp_tr, hΔm_tr, ← Finset.sum_add_distrib]
      unfold traceNorm
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [μ]
      by_cases h : 0 ≤ hdiff.eigenvalues i
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith), abs_of_neg (not_le.mp h), zero_add]
    have hΔp_half : Δp.trace.re = (1 / 2 : ℝ) * traceNorm hdiff := by linarith
    have hΔm_half : Δm.trace.re = (1 / 2 : ℝ) * traceNorm hdiff := by linarith
    -- Helper: `0 ≤ (Q * M).trace.re` for PSD `Q` and PSD `M`:
    have hpsd_tr_nn : ∀ {Q M : Matrix ι ι ℂ}, Q.PosSemidef → M.PosSemidef → 0 ≤ (Q * M).trace.re := by
      intro Q M hQ hM
      have hcyc : (Q * M).trace = (psdSqrt hM * Q * psdSqrt hM).trace := by
        rw [Matrix.trace_mul_cycle, psdSqrt_mul_self hM, Matrix.trace_mul_comm]
      rw [hcyc]
      have hsand : (psdSqrt hM * Q * psdSqrt hM).PosSemidef := sqrt_sandwich_posSemidef hM hQ
      have htr_ge := hsand.trace_nonneg
      exact (Complex.le_def.mp htr_ge).1
    have hP_psd : P.PosSemidef := by
      have h1 : P = Pᴴ * P := by rw [hPh, hP2]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self P
    have h1P_psd : (1 - P).PosSemidef := by
      have h1 : 1 - P = (1 - P)ᴴ * (1 - P) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]
        abel
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    have hp_lo : 0 ≤ (P * Δp).trace.re := hpsd_tr_nn hP_psd hΔp_psd
    have hp_hi : (P * Δp).trace.re ≤ Δp.trace.re := by
      have h := hpsd_tr_nn h1P_psd hΔp_psd
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
      linarith
    have hm_lo : 0 ≤ (P * Δm).trace.re := hpsd_tr_nn hP_psd hΔm_psd
    have hm_hi : (P * Δm).trace.re ≤ Δm.trace.re := by
      have h := hpsd_tr_nn h1P_psd hΔm_psd
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
      linarith
    have hdiff_eq : (P * ρ).trace.re - (P * σ).trace.re = (P * Δp).trace.re - (P * Δm).trace.re := by
      have h1 : P * (ρ - σ) = P * (Δp - Δm) := congrArg (P * ·) hjordan
      have h2 := congrArg (fun M => M.trace.re) h1
      simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h2
      exact h2
    rw [hdiff_eq, abs_le]
    constructor <;> linarith
  -- Part 3: Eq. (S24) from Eq. (S26) + Eq. (S25) applied to the rank-1 projector `Pψ = |ψ⟩⟨ψ|`:
  refine ⟨hS25, hS26, ?_⟩
  intro ψ hψ Pψ
  have hPψ_h : Pψᴴ = Pψ := by
    ext x y; simp [Pψ, Matrix.conjTranspose_apply, mul_comm]
  have hPψ_2 : Pψ * Pψ = Pψ := by
    ext x y
    simp only [Pψ, Matrix.mul_apply, Matrix.of_apply]
    have hfactor : ∑ z : ι, (ψ x * star (ψ z)) * (ψ z * star (ψ y)) =
        (ψ x * star (ψ y)) * ∑ z : ι, star (ψ z) * ψ z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    rw [hfactor]
    have hnorm1 : ∑ z : ι, star (ψ z) * ψ z = 1 := by
      have h1 : ∀ z : ι, star (ψ z) * ψ z = (Complex.normSq (ψ z) : ℂ) := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp_rw [h1, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
    rw [hnorm1, mul_one]
  exact le_trans (hS26 Pψ hPψ_h hPψ_2) hS25

/-! ## Section 4: Four-Qubit Three-Setting Witnesses (p. 3 & Eqs. S15–S18) -/

/-- Collective angular momentum operator `J_a = (1 / 2) ∑_{k=1}^N σ_a^{(k)}` on `N` qubits
for `a ∈ {0, 1, 2}` corresponding to `X, Y, Z` (p. 3 & Eq. S15). -/
noncomputable def collectiveJ (N : ℕ) (a : Fin 3) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  ((2 : ℂ)⁻¹) • ∑ k : Fin N,
    tensorOp (fun i : Fin N => if i = k then pauli1 a.succ else pauli1 0)

/-- Bijection between 4-qubit bitstrings `Fin 4 → Fin 2` and `Fin 16` via big-endian binary encoding. -/
private def bit4Equiv : QubitBasis 4 ≃ Fin 16 where
  toFun x := ⟨8 * (x 0).val + 4 * (x 1).val + 2 * (x 2).val + (x 3).val, by
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt; have h3 := (x 3).isLt; omega⟩
  invFun n := fun i => match i with
    | ⟨0, _⟩ => ⟨(n.val / 8) % 2, Nat.mod_lt _ (by omega)⟩
    | ⟨1, _⟩ => ⟨(n.val / 4) % 2, Nat.mod_lt _ (by omega)⟩
    | ⟨2, _⟩ => ⟨(n.val / 2) % 2, Nat.mod_lt _ (by omega)⟩
    | ⟨3, _⟩ => ⟨n.val % 2, Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    funext i
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt; have h3 := (x 3).isLt
    fin_cases i
    · apply Fin.ext; change ((8 * (x 0).val + 4 * (x 1).val + 2 * (x 2).val + (x 3).val) / 8) % 2 = (x 0).val; omega
    · apply Fin.ext; change ((8 * (x 0).val + 4 * (x 1).val + 2 * (x 2).val + (x 3).val) / 4) % 2 = (x 1).val; omega
    · apply Fin.ext; change ((8 * (x 0).val + 4 * (x 1).val + 2 * (x 2).val + (x 3).val) / 2) % 2 = (x 2).val; omega
    · apply Fin.ext; change (8 * (x 0).val + 4 * (x 1).val + 2 * (x 2).val + (x 3).val) % 2 = (x 3).val; omega
  right_inv n := by
    apply Fin.ext; dsimp only; have hn := n.isLt; omega

private def bit4At (n : Fin 16) (k : Fin 4) : Nat := (bit4Equiv.symm n k).val

private def wt16 (n : Fin 16) : Nat :=
  bit4At n 0 + bit4At n 1 + bit4At n 2 + bit4At n 3

private def dist16 (a b : Fin 16) : Nat :=
  (if bit4At a 0 = bit4At b 0 then 0 else 1) +
  (if bit4At a 1 = bit4At b 1 then 0 else 1) +
  (if bit4At a 2 = bit4At b 2 then 0 else 1) +
  (if bit4At a 3 = bit4At b 3 then 0 else 1)

private def jxInt : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b => if dist16 a b = 1 then 1 else 0

private def myInt : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b =>
    if dist16 a b = 1 then (if wt16 a < wt16 b then -1 else 1) else 0

private def jzInt : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b => if a = b then (4 : ℤ) - 2 * (wt16 a : ℤ) else 0

private def jx2Int : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b => if dist16 a b = 0 then 4 else if dist16 a b = 2 then 2 else 0

private def jx4Int : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b =>
    if dist16 a b = 0 then 40 else if dist16 a b = 2 then 32 else if dist16 a b = 4 then 24 else 0

private def my2Int : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b =>
    if dist16 a b = 0 then -4
    else if dist16 a b = 2 then (if wt16 a = wt16 b then -2 else 2)
    else 0

private def my4Int : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b =>
    if dist16 a b = 0 then 40
    else if dist16 a b = 2 then (if wt16 a = wt16 b then 32 else -32)
    else if dist16 a b = 4 then (if wt16 a % 2 = 0 then 24 else -24)
    else 0

private def jz2Int : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b => if a = b then ((4 : ℤ) - 2 * (wt16 a : ℤ)) ^ 2 else 0

private def jz4Int : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun a b => if a = b then ((4 : ℤ) - 2 * (wt16 a : ℤ)) ^ 4 else 0

private lemma intMatMul_eq {A B C : Matrix (Fin 16) (Fin 16) ℤ}
    (h : ((List.finRange 16).all fun a => (List.finRange 16).all fun b =>
      (((List.finRange 16).map fun k => A a k * B k b).sum == C a b)) = true) :
    A * B = C := by
  ext a b
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  exact h a b

private lemma jxInt_sq : jxInt * jxInt = jx2Int := intMatMul_eq (by decide)

private lemma jx2Int_sq : jx2Int * jx2Int = jx4Int := intMatMul_eq (by decide)

private lemma myInt_sq : myInt * myInt = my2Int := intMatMul_eq (by decide)

private lemma my2Int_sq : my2Int * my2Int = my4Int := intMatMul_eq (by decide)

private lemma jzInt_sq : jzInt * jzInt = jz2Int := intMatMul_eq (by decide)

private lemma jz2Int_sq : jz2Int * jz2Int = jz4Int := intMatMul_eq (by decide)

/-- Lift a `Fin 16` integer matrix to a `QubitBasis 4` complex matrix via `bit4Equiv`. -/
private def liftInt16 (M : Matrix (Fin 16) (Fin 16) ℤ) :
    Matrix (QubitBasis 4) (QubitBasis 4) ℂ :=
  Matrix.of fun x y => (M (bit4Equiv x) (bit4Equiv y) : ℂ)

private lemma liftInt16_mul (A B : Matrix (Fin 16) (Fin 16) ℤ) :
    liftInt16 A * liftInt16 B = liftInt16 (A * B) := by
  ext x y
  simp only [liftInt16, Matrix.mul_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
  exact Equiv.sum_comp bit4Equiv (fun k => (A (bit4Equiv x) k : ℂ) * (B k (bit4Equiv y) : ℂ))

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma hammingWeight_eq_wt16 (x : QubitBasis 4) :
    hammingWeight x = wt16 (bit4Equiv x) := by
  unfold hammingWeight wt16 bit4At
  simp only [Equiv.symm_apply_apply]
  have hcard : (Finset.univ.filter (fun k : Fin 4 => x k = 1)).card =
      ∑ k : Fin 4, if x k = 1 then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcard, Fin.sum_univ_four]
  rcases fin2_cases (x 0) with h0 | h0 <;>
  rcases fin2_cases (x 1) with h1 | h1 <;>
  rcases fin2_cases (x 2) with h2 | h2 <;>
  rcases fin2_cases (x 3) with h3 | h3 <;>
  simp [h0, h1, h2, h3]

private lemma two_smul_collectiveJ_4_0 :
    (2 : ℂ) • collectiveJ 4 0 = liftInt16 jxInt := by
  ext x y
  simp only [collectiveJ, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul,
    tensorOp, Matrix.of_apply, Fin.sum_univ_four, Fin.prod_univ_four, Matrix.add_apply,
    liftInt16, jxInt, dist16, bit4At, Equiv.symm_apply_apply]
  rcases fin2_cases (x 0) with hx0 | hx0 <;>
  rcases fin2_cases (x 1) with hx1 | hx1 <;>
  rcases fin2_cases (x 2) with hx2 | hx2 <;>
  rcases fin2_cases (x 3) with hx3 | hx3 <;>
  rcases fin2_cases (y 0) with hy0 | hy0 <;>
  rcases fin2_cases (y 1) with hy1 | hy1 <;>
  rcases fin2_cases (y 2) with hy2 | hy2 <;>
  rcases fin2_cases (y 3) with hy3 | hy3 <;>
  simp [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, pauli1]

private lemma two_smul_collectiveJ_4_1 :
    (2 : ℂ) • collectiveJ 4 1 = Complex.I • liftInt16 myInt := by
  ext x y
  rw [collectiveJ, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, tensorOp, Matrix.of_apply,
    Fin.sum_univ_four, Fin.prod_univ_four, Matrix.add_apply, liftInt16, myInt, dist16, wt16, bit4At,
    Equiv.symm_apply_apply]
  rcases fin2_cases (x 0) with hx0 | hx0 <;>
  rcases fin2_cases (x 1) with hx1 | hx1 <;>
  rcases fin2_cases (x 2) with hx2 | hx2 <;>
  rcases fin2_cases (x 3) with hx3 | hx3 <;>
  rcases fin2_cases (y 0) with hy0 | hy0 <;>
  rcases fin2_cases (y 1) with hy1 | hy1 <;>
  rcases fin2_cases (y 2) with hy2 | hy2 <;>
  rcases fin2_cases (y 3) with hy3 | hy3 <;>
  simp [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, pauli1]

private lemma two_smul_collectiveJ_4_2 :
    (2 : ℂ) • collectiveJ 4 2 = liftInt16 jzInt := by
  ext x y
  simp only [collectiveJ, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul,
    tensorOp, Matrix.of_apply, Fin.sum_univ_four, Fin.prod_univ_four, Matrix.add_apply,
    liftInt16, jzInt, wt16, bit4At, Equiv.symm_apply_apply]
  have heq_iff : (bit4Equiv x = bit4Equiv y) ↔ (x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3) := by
    constructor
    · intro h; have hxy := bit4Equiv.injective h; exact ⟨by rw [hxy], by rw [hxy], by rw [hxy], by rw [hxy]⟩
    · rintro ⟨h0, h1, h2, h3⟩; congr 1; funext i; fin_cases i <;> assumption
  simp only [heq_iff]
  rcases fin2_cases (x 0) with hx0 | hx0 <;>
  rcases fin2_cases (x 1) with hx1 | hx1 <;>
  rcases fin2_cases (x 2) with hx2 | hx2 <;>
  rcases fin2_cases (x 3) with hx3 | hx3 <;>
  rcases fin2_cases (y 0) with hy0 | hy0 <;>
  rcases fin2_cases (y 1) with hy1 | hy1 <;>
  rcases fin2_cases (y 2) with hy2 | hy2 <;>
  rcases fin2_cases (y 3) with hy3 | hy3 <;>
  simp [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, pauli1] <;> norm_num

private lemma collectiveJ4_powers :
    let Jx := collectiveJ 4 0
    let Jy := collectiveJ 4 1
    let Jz := collectiveJ 4 2
    (4 : ℂ) • (Jx * Jx) = liftInt16 jx2Int ∧
    (16 : ℂ) • (Jx * Jx * Jx * Jx) = liftInt16 jx4Int ∧
    (4 : ℂ) • (Jy * Jy) = (-1 : ℂ) • liftInt16 my2Int ∧
    (16 : ℂ) • (Jy * Jy * Jy * Jy) = liftInt16 my4Int ∧
    (4 : ℂ) • (Jz * Jz) = liftInt16 jz2Int ∧
    (16 : ℂ) • (Jz * Jz * Jz * Jz) = liftInt16 jz4Int := by
  intro Jx Jy Jz
  have hJx2 : (4 : ℂ) • (Jx * Jx) = liftInt16 jx2Int := by
    have h1 : ((2 : ℂ) • Jx) * ((2 : ℂ) • Jx) = (4 : ℂ) • (Jx * Jx) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [← h1, two_smul_collectiveJ_4_0, liftInt16_mul, jxInt_sq]
  have hJx4 : (16 : ℂ) • (Jx * Jx * Jx * Jx) = liftInt16 jx4Int := by
    have h1 : ((4 : ℂ) • (Jx * Jx)) * ((4 : ℂ) • (Jx * Jx)) = (16 : ℂ) • (Jx * Jx * Jx * Jx) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]; norm_num
    rw [← h1, hJx2, liftInt16_mul, jx2Int_sq]
  have hJy2 : (4 : ℂ) • (Jy * Jy) = (-1 : ℂ) • liftInt16 my2Int := by
    have h1 : ((2 : ℂ) • Jy) * ((2 : ℂ) • Jy) = (4 : ℂ) • (Jy * Jy) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [← h1, two_smul_collectiveJ_4_1, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, liftInt16_mul, myInt_sq]
  have hJy4 : (16 : ℂ) • (Jy * Jy * Jy * Jy) = liftInt16 my4Int := by
    have h1 : ((4 : ℂ) • (Jy * Jy)) * ((4 : ℂ) • (Jy * Jy)) = (16 : ℂ) • (Jy * Jy * Jy * Jy) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]; norm_num
    rw [← h1, hJy2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, one_mul, one_smul,
      liftInt16_mul, my2Int_sq]
  have hJz2 : (4 : ℂ) • (Jz * Jz) = liftInt16 jz2Int := by
    have h1 : ((2 : ℂ) • Jz) * ((2 : ℂ) • Jz) = (4 : ℂ) • (Jz * Jz) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [← h1, two_smul_collectiveJ_4_2, liftInt16_mul, jzInt_sq]
  have hJz4 : (16 : ℂ) • (Jz * Jz * Jz * Jz) = liftInt16 jz4Int := by
    have h1 : ((4 : ℂ) • (Jz * Jz)) * ((4 : ℂ) • (Jz * Jz)) = (16 : ℂ) • (Jz * Jz * Jz * Jz) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]; norm_num
    rw [← h1, hJz2, liftInt16_mul, jz2Int_sq]
  exact ⟨hJx2, hJx4, hJy2, hJy4, hJz2, hJz4⟩

/-- Helper: integer matrix `M` equal to a nonnegative weighted sum of real outer products lifts to
a PSD complex matrix. -/
private lemma posSemidef_of_int_outer_sum {K : ℕ} (c : Fin K → ℕ) (v : Fin K → Fin 16 → ℤ) :
    (liftInt16 (Matrix.of fun a b => ∑ k : Fin K, (c k : ℤ) * v k a * v k b)).PosSemidef := by
  have heq : liftInt16 (Matrix.of fun a b => ∑ k : Fin K, (c k : ℤ) * v k a * v k b) =
      ∑ k : Fin K, ((c k : ℕ) : ℂ) •
        Matrix.of fun (x y : QubitBasis 4) => (v k (bit4Equiv x) : ℂ) * star (v k (bit4Equiv y) : ℂ) := by
    ext x y
    simp only [liftInt16, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast, Complex.star_def, map_intCast, mul_assoc]
  rw [heq]
  refine Finset.sum_induction _ (fun (M : Matrix (QubitBasis 4) (QubitBasis 4) ℂ) => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun k _ => ?_)
  have hrank1 : (Matrix.of fun (x y : QubitBasis 4) =>
      (v k (bit4Equiv x) : ℂ) * star (v k (bit4Equiv y) : ℂ)).PosSemidef := by
    let u : QubitBasis 4 → ℂ := fun x => (v k (bit4Equiv x) : ℂ)
    let M : Matrix (QubitBasis 4) (QubitBasis 4) ℂ :=
      Matrix.of fun x y => if x = (fun _ => 0) then star (u y) else 0
    have hMM : Mᴴ * M = Matrix.of fun x y => u x * star (u y) := by
      ext x y
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (fun _ : Fin 4 => (0 : Fin 2))]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hMM]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  exact hrank1.smul (Complex.le_def.mpr ⟨Nat.cast_nonneg _, rfl⟩)

/-- Helper: if `A - B` is PSD and `ρ` is PSD, then `Tr(B ρ).re ≤ Tr(A ρ).re`. -/
private lemma trace_re_le_of_sub_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B ρ : Matrix ι ι ℂ} (hAB : (A - B).PosSemidef) (hρ : ρ.PosSemidef) :
    (B * ρ).trace.re ≤ (A * ρ).trace.re := by
  have hcyc : ((A - B) * ρ).trace = (psdSqrt hρ * (A - B) * psdSqrt hρ).trace := by
    rw [Matrix.trace_mul_cycle, psdSqrt_mul_self hρ, Matrix.trace_mul_comm]
  have hsand : (psdSqrt hρ * (A - B) * psdSqrt hρ).PosSemidef := sqrt_sandwich_posSemidef hρ hAB
  have hnn : 0 ≤ ((A - B) * ρ).trace.re := by
    rw [hcyc]; exact (Complex.le_def.mp hsand.trace_nonneg).1
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

/-- **Four-qubit three-setting symmetric-subspace lower bound (p. 3 of arXiv:1005.3313v4)**:
Define `L_s = (1/18) ((J_x^4 + J_y^4 + J_z^4) - (J_x^2 + J_y^2 + J_z^2))`. Then:
1. Operator inequality `P_s - L_s ≥ 0` (exact rank-3 PSD decomposition);
2. For every 4-qubit density matrix `ρ`, `Tr(P_s ρ).re ≥ Tr(L_s ρ).re`;
3. Sharpness on the 4-qubit symmetric Dicke state `|D_4^{(2)}⟩`: `Tr(L_s |D_4^{(2)}⟩⟨D_4^{(2)}|) = 1`. -/
theorem symSubspaceProj_four_qubit_lower_bound :
    let Jx := collectiveJ 4 0
    let Jy := collectiveJ 4 1
    let Jz := collectiveJ 4 2
    let Ls : Matrix (QubitBasis 4) (QubitBasis 4) ℂ :=
      ((18 : ℂ)⁻¹) • ((Jx * Jx * Jx * Jx + Jy * Jy * Jy * Jy + Jz * Jz * Jz * Jz) -
        (Jx * Jx + Jy * Jy + Jz * Jz))
    (symSubspaceProj 4 - Ls).PosSemidef ∧
    (∀ ρ : Matrix (QubitBasis 4) (QubitBasis 4) ℂ, ρ.PosSemidef →
      (Ls * ρ).trace.re ≤ (symSubspaceProj 4 * ρ).trace.re) ∧
    (Ls * dickeProj 4 2).trace = 1 := by
  intro Jx Jy Jz Ls
  -- Express `288 • (symSubspaceProj 4 - Ls)` as an explicit rank-3 integer outer-product sum:
  let ps288Int : Matrix (Fin 16) (Fin 16) ℤ :=
    Matrix.of fun a b =>
      if wt16 a = wt16 b then
        if wt16 a = 0 ∨ wt16 a = 4 then 288
        else if wt16 a = 1 ∨ wt16 a = 3 then 72
        else 48
      else 0
  let vPs : Fin 3 → Fin 16 → ℤ := fun k a => match k with
    | ⟨0, _⟩ => if a.val = 0 then 1 else if a.val = 15 then -1 else 0
    | ⟨1, _⟩ => if wt16 a = 1 then 1 else 0
    | ⟨2, _⟩ => if wt16 a = 3 then 1 else 0
  let cPs : Fin 3 → ℕ := ![48, 24, 24]
  have hint_eq : ∀ a b : Fin 16,
      ps288Int a b - (jx4Int a b + my4Int a b + jz4Int a b) +
        4 * (jx2Int a b - my2Int a b + jz2Int a b) =
      ∑ k : Fin 3, (cPs k : ℤ) * vPs k a * vPs k b := by decide
  have hPs288 : (288 : ℂ) • symSubspaceProj 4 = liftInt16 ps288Int := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, symSubspaceProj, dickeProj, dickeVec,
      Matrix.sum_apply, Matrix.of_apply, liftInt16, ps288Int, hammingWeight_eq_wt16]
    have hwx : wt16 (bit4Equiv x) < 5 := by
      have := hammingWeight_le x; rw [hammingWeight_eq_wt16] at this; omega
    have hsum_single : ∑ n : Fin 5,
        (if wt16 (bit4Equiv x) = n.val then (((Real.sqrt ((4 : ℕ).choose n.val : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
        star (if wt16 (bit4Equiv y) = n.val then (((Real.sqrt ((4 : ℕ).choose n.val : ℝ))⁻¹ : ℝ) : ℂ) else 0) =
        if wt16 (bit4Equiv x) = wt16 (bit4Equiv y) then
          ((((4 : ℕ).choose (wt16 (bit4Equiv x)) : ℝ)⁻¹ : ℝ) : ℂ)
        else 0 := by
      rw [Finset.sum_eq_single ⟨wt16 (bit4Equiv x), hwx⟩]
      · simp only [↓reduceIte]
        by_cases hxy : wt16 (bit4Equiv x) = wt16 (bit4Equiv y)
        · simp only [hxy, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        · have hne : wt16 (bit4Equiv y) ≠ wt16 (bit4Equiv x) := Ne.symm hxy
          simp [hxy, hne]
      · intro n _ hn
        have hne : wt16 (bit4Equiv x) ≠ n.val := fun h => hn (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_single]
    by_cases hxy : wt16 (bit4Equiv x) = wt16 (bit4Equiv y)
    · simp only [hxy, ↓reduceIte]
      have hwy : wt16 (bit4Equiv y) ≤ 4 := by omega
      interval_cases hw : wt16 (bit4Equiv y) <;>
        norm_num [Nat.choose]
    · simp [hxy]
  obtain ⟨hJx2, hJx4, hJy2, hJy4, hJz2, hJz4⟩ := collectiveJ4_powers
  have h288 : (288 : ℂ) • (symSubspaceProj 4 - Ls) =
      liftInt16 (Matrix.of fun a b => ∑ k : Fin 3, (cPs k : ℤ) * vPs k a * vPs k b) := by
    have hLs288 : (288 : ℂ) • Ls =
        ((16 : ℂ) • (Jx * Jx * Jx * Jx) + (16 : ℂ) • (Jy * Jy * Jy * Jy) +
          (16 : ℂ) • (Jz * Jz * Jz * Jz)) -
        ((4 : ℂ) • ((4 : ℂ) • (Jx * Jx)) + (4 : ℂ) • ((4 : ℂ) • (Jy * Jy)) +
          (4 : ℂ) • ((4 : ℂ) • (Jz * Jz))) := by
      dsimp only [Ls]
      rw [smul_smul]
      have h16 : (288 : ℂ) * (18 : ℂ)⁻¹ = 16 := by norm_num
      rw [h16]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [smul_sub, hPs288, hLs288, hJx2, hJx4, hJy2, hJy4, hJz2, hJz4]
    ext x y
    simp only [liftInt16, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have h := congrArg (Int.cast (R := ℂ)) (hint_eq (bit4Equiv x) (bit4Equiv y))
    push_cast at h
    linear_combination h
  have hpsd288 : ((288 : ℂ) • (symSubspaceProj 4 - Ls)).PosSemidef := by
    rw [h288]; exact posSemidef_of_int_outer_sum cPs vPs
  have hpsd : (symSubspaceProj 4 - Ls).PosSemidef := by
    have h1 : symSubspaceProj 4 - Ls = ((288 : ℂ)⁻¹) • ((288 : ℂ) • (symSubspaceProj 4 - Ls)) := by
      rw [smul_smul, inv_mul_cancel₀ (by norm_num : (288 : ℂ) ≠ 0), one_smul]
    rw [h1]
    exact hpsd288.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
  refine ⟨hpsd, fun ρ hρ => trace_re_le_of_sub_posSemidef hpsd hρ, ?_⟩
  -- Sharpness on `|D_4^{(2)}⟩`: `Tr((Ps - Ls) |D_4^{(2)}⟩⟨D_4^{(2)}|) = 0` and `Tr(Ps |D_4^{(2)}⟩⟨D_4^{(2)}|) = 1`:
  have hd42_diff : ((288 : ℂ) • (symSubspaceProj 4 - Ls) * dickeProj 4 2).trace = 0 := by
    rw [h288]
    have hzero : ∀ a b : Fin 16, wt16 a = 2 → wt16 b = 2 →
        (∑ k : Fin 3, (cPs k : ℤ) * vPs k a * vPs k b) = 0 := by decide
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, liftInt16, dickeProj, dickeVec,
      Matrix.of_apply, hammingWeight_eq_wt16]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : wt16 (bit4Equiv x) = 2 ∧ wt16 (bit4Equiv y) = 2
    · rw [hzero (bit4Equiv x) (bit4Equiv y) hxy.1 hxy.2, Int.cast_zero, zero_mul]
    · by_cases hx : wt16 (bit4Equiv x) = 2
      · have hy : wt16 (bit4Equiv y) ≠ 2 := fun h => hxy ⟨hx, h⟩
        simp [hy]
      · simp [hx]
  have hd42_Ps : (symSubspaceProj 4 * dickeProj 4 2).trace = 1 := by
    have h1 : (288 : ℂ) * (symSubspaceProj 4 * dickeProj 4 2).trace = 288 := by
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hPs288]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, liftInt16, dickeProj, dickeVec,
        Matrix.of_apply, hammingWeight_eq_wt16]
      have hcomp := Equiv.sum_comp bit4Equiv (fun a => ∑ b : Fin 16,
        (ps288Int a b : ℂ) *
        ((if wt16 b = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
         star (if wt16 a = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0)))
      have heq_sum : (∑ x : QubitBasis 4, ∑ y : QubitBasis 4,
          (ps288Int (bit4Equiv x) (bit4Equiv y) : ℂ) *
          ((if wt16 (bit4Equiv y) = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
           star (if wt16 (bit4Equiv x) = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0))) =
        ∑ a : Fin 16, ∑ b : Fin 16,
          (ps288Int a b : ℂ) *
          ((if wt16 b = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
           star (if wt16 a = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0)) := by
        rw [← hcomp]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Equiv.sum_comp bit4Equiv (fun b =>
          (ps288Int (bit4Equiv x) b : ℂ) *
          ((if wt16 b = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
           star (if wt16 (bit4Equiv x) = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0)))
      rw [heq_sum]
      have hfactor : ∀ a b : Fin 16,
          (ps288Int a b : ℂ) *
          ((if wt16 b = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
           star (if wt16 a = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0)) =
          ((if wt16 a = 2 ∧ wt16 b = 2 then ps288Int a b else 0 : ℤ) : ℂ) * ((6 : ℂ)⁻¹) := by
        intro a b
        by_cases ha : wt16 a = 2 <;> by_cases hb : wt16 b = 2
        · simp only [ha, hb, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          have h42 : ((4 : ℕ).choose 2 : ℝ) = 6 := by norm_num [Nat.choose]
          rw [h42]; push_cast; rfl
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      simp_rw [hfactor, ← Finset.sum_mul, ← Int.cast_sum]
      have hsum_int : (∑ a : Fin 16, ∑ b : Fin 16,
          if wt16 a = 2 ∧ wt16 b = 2 then ps288Int a b else 0) = 1728 := by decide
      rw [hsum_int]; norm_num
    have hne : (288 : ℂ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ hne (by rw [h1, mul_one])
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul, Matrix.trace_sub, hd42_Ps] at hd42_diff
  have hne : (288 : ℂ) ≠ 0 := by norm_num
  have hsub0 : 1 - (Ls * dickeProj 4 2).trace = 0 := (mul_eq_zero.mp hd42_diff).resolve_left hne
  exact (sub_eq_zero.mp hsub0).symm

/-- **Four-qubit three-setting Dicke witness & fidelity bound (Eqs. S15–S18, p. 6 of arXiv:1005.3313v4)**:
Define the three-setting witness (Eq. S15)
`W_{D(4,2)}^{(P3)} = 2 I + (1/6)(J_x^2 + J_y^2 - J_x^4 - J_y^4) + (31/12) J_z^2 - (7/12) J_z^4`
and the projector witness (Eq. S17) `W_{D(4,2)}^{(P)} = (2/3) I - |D_4^{(2)}⟩⟨D_4^{(2)}|`. Then:
1. **Eq. (S16)**: `W_{D(4,2)}^{(P3)} - 3 W_{D(4,2)}^{(P)} ≥ 0` (exact rank-7 PSD decomposition);
2. **Eq. (S18)**: For every 4-qubit density matrix `ρ` (`ρ ≥ 0`, `Tr ρ = 1`),
   `F_{D(4,2)}(ρ) = Tr(|D_4^{(2)}⟩⟨D_4^{(2)}| ρ).re ≥ 2/3 - (1/3) Tr(W_{D(4,2)}^{(P3)} ρ).re`;
3. Sharpness on `|D_4^{(2)}⟩`: `Tr(W_{D(4,2)}^{(P3)} |D_4^{(2)}⟩⟨D_4^{(2)}|) = -1` and
   `Tr(|D_4^{(2)}⟩⟨D_4^{(2)}| |D_4^{(2)}⟩⟨D_4^{(2)}|) = 1`, achieving exact equality in Eq. (S18). -/
theorem dicke_witness_eqS15_S18 :
    let Jx := collectiveJ 4 0
    let Jy := collectiveJ 4 1
    let Jz := collectiveJ 4 2
    let WP3 : Matrix (QubitBasis 4) (QubitBasis 4) ℂ :=
      (2 : ℂ) • (1 : Matrix (QubitBasis 4) (QubitBasis 4) ℂ) +
      ((6 : ℂ)⁻¹) • (Jx * Jx + Jy * Jy - Jx * Jx * Jx * Jx - Jy * Jy * Jy * Jy) +
      ((31 : ℂ) / 12) • (Jz * Jz) -
      ((7 : ℂ) / 12) • (Jz * Jz * Jz * Jz)
    let WP : Matrix (QubitBasis 4) (QubitBasis 4) ℂ :=
      ((2 : ℂ) / 3) • (1 : Matrix (QubitBasis 4) (QubitBasis 4) ℂ) - dickeProj 4 2
    (WP3 - (3 : ℂ) • WP).PosSemidef ∧
    (∀ ρ : Matrix (QubitBasis 4) (QubitBasis 4) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      (2 / 3 : ℝ) - (1 / 3 : ℝ) * (WP3 * ρ).trace.re ≤ (dickeProj 4 2 * ρ).trace.re) ∧
    (WP3 * dickeProj 4 2).trace = -1 ∧ (dickeProj 4 2 * dickeProj 4 2).trace = 1 := by
  intro Jx Jy Jz WP3 WP
  let d42_576Int : Matrix (Fin 16) (Fin 16) ℤ :=
    Matrix.of fun a b => if wt16 a = 2 ∧ wt16 b = 2 then 96 else 0
  let uW : Fin 7 → Fin 16 → ℤ := fun k a => match k with
    | ⟨0, _⟩ => if a.val = 0 then 1 else if a.val = 15 then -1 else 0
    | ⟨1, _⟩ => if a.val = 1 then 3 else if a.val = 2 ∨ a.val = 4 ∨ a.val = 8 then -1 else 0
    | ⟨2, _⟩ => if a.val = 2 then 2 else if a.val = 4 ∨ a.val = 8 then -1 else 0
    | ⟨3, _⟩ => if a.val = 4 then 1 else if a.val = 8 then -1 else 0
    | ⟨4, _⟩ => if a.val = 7 then 3 else if a.val = 11 ∨ a.val = 13 ∨ a.val = 14 then -1 else 0
    | ⟨5, _⟩ => if a.val = 11 then 2 else if a.val = 13 ∨ a.val = 14 then -1 else 0
    | ⟨6, _⟩ => if a.val = 13 then 1 else if a.val = 14 then -1 else 0
  let cW : Fin 7 → ℕ := ![96, 32, 64, 192, 32, 64, 192]
  have hint_eq : ∀ a b : Fin 16,
      8 * (jx2Int a b - my2Int a b) - 2 * (jx4Int a b + my4Int a b) +
        124 * jz2Int a b - 7 * jz4Int a b + d42_576Int a b =
      ∑ k : Fin 7, (cW k : ℤ) * uW k a * uW k b := by decide
  have hd42_576 : (576 : ℂ) • dickeProj 4 2 = liftInt16 d42_576Int := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, dickeProj, dickeVec, Matrix.of_apply, liftInt16,
      d42_576Int, hammingWeight_eq_wt16]
    by_cases ha : wt16 (bit4Equiv x) = 2 <;> by_cases hb : wt16 (bit4Equiv y) = 2
    · simp only [ha, hb, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have h42 : ((4 : ℕ).choose 2 : ℝ) = 6 := by norm_num [Nat.choose]
      rw [h42]; norm_num
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  obtain ⟨hJx2, hJx4, hJy2, hJy4, hJz2, hJz4⟩ := collectiveJ4_powers
  have h192 : (192 : ℂ) • (WP3 - (3 : ℂ) • WP) =
      liftInt16 (Matrix.of fun a b => ∑ k : Fin 7, (cW k : ℤ) * uW k a * uW k b) := by
    have hstep : (192 : ℂ) • (WP3 - (3 : ℂ) • WP) =
        (8 : ℂ) • ((4 : ℂ) • (Jx * Jx) + (4 : ℂ) • (Jy * Jy)) -
        (2 : ℂ) • ((16 : ℂ) • (Jx * Jx * Jx * Jx) + (16 : ℂ) • (Jy * Jy * Jy * Jy)) +
        (124 : ℂ) • ((4 : ℂ) • (Jz * Jz)) -
        (7 : ℂ) • ((16 : ℂ) • (Jz * Jz * Jz * Jz)) +
        (576 : ℂ) • dickeProj 4 2 := by
      dsimp only [WP3, WP]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hstep, hJx2, hJx4, hJy2, hJy4, hJz2, hJz4, hd42_576]
    ext x y
    simp only [liftInt16, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have h := congrArg (Int.cast (R := ℂ)) (hint_eq (bit4Equiv x) (bit4Equiv y))
    push_cast at h
    linear_combination h
  have hpsd192 : ((192 : ℂ) • (WP3 - (3 : ℂ) • WP)).PosSemidef := by
    rw [h192]; exact posSemidef_of_int_outer_sum cW uW
  have hpsd : (WP3 - (3 : ℂ) • WP).PosSemidef := by
    have h1 : WP3 - (3 : ℂ) • WP = ((192 : ℂ)⁻¹) • ((192 : ℂ) • (WP3 - (3 : ℂ) • WP)) := by
      rw [smul_smul, inv_mul_cancel₀ (by norm_num : (192 : ℂ) ≠ 0), one_smul]
    rw [h1]
    exact hpsd192.smul (Complex.le_def.mpr ⟨by norm_num, by simp⟩)
  have hS18 : ∀ ρ : Matrix (QubitBasis 4) (QubitBasis 4) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      (2 / 3 : ℝ) - (1 / 3 : ℝ) * (WP3 * ρ).trace.re ≤ (dickeProj 4 2 * ρ).trace.re := by
    intro ρ hρ hρtr
    have hle := trace_re_le_of_sub_posSemidef hpsd hρ
    have h3WP : (((3 : ℂ) • WP) * ρ).trace.re = 2 - 3 * (dickeProj 4 2 * ρ).trace.re := by
      dsimp only [WP]
      rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_sub, Matrix.trace_smul, hρtr]
      simp only [smul_eq_mul, mul_one, Complex.mul_re, Complex.sub_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero]
      have h23 : ((2 : ℂ) / 3).re = 2 / 3 := by norm_num
      rw [h23]; ring
    rw [h3WP] at hle
    linarith
  -- Sharpness on `|D_4^{(2)}⟩`:
  have hd42_sq_tr : (dickeProj 4 2 * dickeProj 4 2).trace = 1 := by
    have h1 : (576 : ℂ) * (dickeProj 4 2 * dickeProj 4 2).trace = 576 := by
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hd42_576]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, liftInt16, dickeProj, dickeVec,
        Matrix.of_apply, hammingWeight_eq_wt16]
      have heq_sum : (∑ x : QubitBasis 4, ∑ y : QubitBasis 4,
          (d42_576Int (bit4Equiv x) (bit4Equiv y) : ℂ) *
          ((if wt16 (bit4Equiv y) = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
           star (if wt16 (bit4Equiv x) = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0))) =
        ∑ a : Fin 16, ∑ b : Fin 16,
          (d42_576Int a b : ℂ) *
          ((if wt16 b = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
           star (if wt16 a = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0)) := by
        rw [← Equiv.sum_comp bit4Equiv (fun a => ∑ b : Fin 16,
          (d42_576Int a b : ℂ) *
          ((if wt16 b = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
           star (if wt16 a = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0)))]
        refine Finset.sum_congr rfl fun x _ => Equiv.sum_comp bit4Equiv (fun b =>
          (d42_576Int (bit4Equiv x) b : ℂ) *
          ((if wt16 b = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
           star (if wt16 (bit4Equiv x) = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0)))
      rw [heq_sum]
      have hfactor : ∀ a b : Fin 16,
          (d42_576Int a b : ℂ) *
          ((if wt16 b = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
           star (if wt16 a = 2 then (((Real.sqrt ((4 : ℕ).choose 2 : ℝ))⁻¹ : ℝ) : ℂ) else 0)) =
          ((if wt16 a = 2 ∧ wt16 b = 2 then d42_576Int a b else 0 : ℤ) : ℂ) * ((6 : ℂ)⁻¹) := by
        intro a b
        by_cases ha : wt16 a = 2 <;> by_cases hb : wt16 b = 2
        · simp only [ha, hb, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          have h42 : ((4 : ℕ).choose 2 : ℝ) = 6 := by norm_num [Nat.choose]
          rw [h42]; push_cast; rfl
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      simp_rw [hfactor, ← Finset.sum_mul, ← Int.cast_sum]
      have hsum_int : (∑ a : Fin 16, ∑ b : Fin 16,
          if wt16 a = 2 ∧ wt16 b = 2 then d42_576Int a b else 0) = 3456 := by decide
      rw [hsum_int]; norm_num
    exact mul_left_cancel₀ (by norm_num : (576 : ℂ) ≠ 0) (by rw [h1, mul_one])
  have hd42_tr : (dickeProj 4 2).trace = 1 := by
    have h1 : (576 : ℂ) * (dickeProj 4 2).trace = 576 := by
      rw [← smul_eq_mul, ← Matrix.trace_smul, hd42_576]
      simp only [Matrix.trace, Matrix.diag_apply, liftInt16, Matrix.of_apply]
      rw [Equiv.sum_comp bit4Equiv (fun a => (d42_576Int a a : ℂ)), ← Int.cast_sum]
      have hsum_int : (∑ a : Fin 16, d42_576Int a a) = 576 := by decide
      rw [hsum_int]; norm_num
    exact mul_left_cancel₀ (by norm_num : (576 : ℂ) ≠ 0) (by rw [h1, mul_one])
  have hd42_WP3 : (WP3 * dickeProj 4 2).trace = -1 := by
    have hdiff0 : ((192 : ℂ) • (WP3 - (3 : ℂ) • WP) * dickeProj 4 2).trace = 0 := by
      rw [h192]
      have hzero : ∀ a b : Fin 16, wt16 a = 2 → wt16 b = 2 →
          (∑ k : Fin 7, (cW k : ℤ) * uW k a * uW k b) = 0 := by decide
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, liftInt16, dickeProj, dickeVec,
        Matrix.of_apply, hammingWeight_eq_wt16]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : wt16 (bit4Equiv x) = 2 ∧ wt16 (bit4Equiv y) = 2
      · rw [hzero (bit4Equiv x) (bit4Equiv y) hxy.1 hxy.2, Int.cast_zero, zero_mul]
      · by_cases hx : wt16 (bit4Equiv x) = 2
        · have hy : wt16 (bit4Equiv y) ≠ 2 := fun h => hxy ⟨hx, h⟩
          simp [hy]
        · simp [hx]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hdiff0
    have hsub0 : ((WP3 - (3 : ℂ) • WP) * dickeProj 4 2).trace = 0 :=
      (mul_eq_zero.mp hdiff0).resolve_left (by norm_num)
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hsub0
    have hWP_d42 : (WP * dickeProj 4 2).trace = -((1 : ℂ) / 3) := by
      dsimp only [WP]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, hd42_tr, hd42_sq_tr]
      ring
    rw [hWP_d42] at hsub0
    linear_combination hsub0
  exact ⟨hpsd, hS18, hd42_WP3, hd42_sq_tr⟩

end QatlibQuantumMeasurement.Papers.Toth10
