module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import QatlibQuantumMeasurement.Papers.HeraldedQST10.HeraldedMPS
public import QatlibQuantumMeasurement.Papers.SingleCopy09.StateRestorationAndTomography

/-!
# Heralded Polynomial-Time Quantum State Tomography: Operator Gap, MPS Uniqueness & Sample Complexity

Full operator-level and finite-sample companion to `HeraldedMPS.lean` for
S. T. Flammia, D. Gross, S. D. Bartlett, and R. Somma,
*Heralded Polynomial-Time Quantum State Tomography*, arXiv:1002.3839v2:

1. **Two-Projection Operator Anticommutator Inequality (`Eq. 6`, p. 3)**:
   For any two orthogonal projections `P, Q : Matrix ι ι ℂ` and any `γ ≥ 0` bounding the square
   root of every non-unit eigenvalue of `P * Q * P`, the exact operator inequality
   `P * Q + Q * P + γ • (P + Q) ≥ 0` holds as `Matrix.PosSemidef`.
2. **Parent-Hamiltonian Operator Gap & Ground-Space Energy Bound (`Eq. 5`, pp. 3–4)**:
   For both open-chain and periodic-chain local projections `H = ∑_j h_j` with commuting
   non-adjacent terms and adjacent non-unit spectral bound `γ`, proves `H² ≥ (1 - 2γ) H`,
   every nonzero eigenvalue `E ≥ 1 - 2γ`, the operator bound `H ≥ (1 - 2γ)(1 - P_G)` onto the
   ground-space projector `P_G` (covering both unique and degenerate ground spaces, p. 4), and
   `(1 - 2γ)(1 - Tr(P_G ρ)) ≤ Tr(H ρ)` for every density matrix `ρ`.
3. **Matrix-Level Local Trace-Norm Error Propagation & End-to-End Certificate (`Eqs. 1–2`, pp. 2–3)**:
   Connects local trace-norm errors `‖ρ_j - σ_j‖_tr ≤ ε_j` via Qatlib's `Matrix.traceNorm`
   directly to the parent-Hamiltonian operator gap, proving `F(|Ψ⟩, ρ) = √⟨Ψ|ρ|Ψ⟩ ≥ √(1 - τ)`.
4. **Periodic MPS (`Eq. 3`), Two-Site Map `Γ_j` (`Eq. 4`), Frustration-Freeness & Ground-State Uniqueness (pp. 2–3)**:
   Defines periodic MPS amplitudes `Tr(A_0^{s_0} ⋯ A_{n-1}^{s_{n-1}})` and two-site maps `Γ_j`,
   proves frustration-freeness on every cyclic adjacent pair, and proves complete **ground-state
   uniqueness** (`Φ = α • |Ψ⟩`) for all finite non-translationally-invariant injective MPS (`n ≥ 2`).
5. **GHZ Degeneracy & Finitely Correlated Operator Space (`Eq. 7`, p. 4)**:
   Proves that all proper local reduced density matrices of `|GHZ_φ⟩` are independent of `φ`
   while `⟨GHZ_φ | X^{⊗n} | GHZ_φ⟩ = cos φ`, and proves `finrank ℂ {Tr_R(|Ψ⟩⟨Ψ| A_R)} ≤ D²` for
   any bipartite pure state of Schmidt rank `≤ D`.
6. **High-Probability Polynomial Sample Complexity (pp. 1–2, footnote [22])**:
   Combines trace-norm vs. Hilbert–Schmidt conversion `‖Δ‖_tr ≤ √d_loc ‖Δ‖_HS` with
   `SingleCopy09.hoeffding_eq4` and the union bound across all `m · d_loc²` local observables to
   establish an explicit polynomial-in-`n` copy count guaranteeing Eq. (1) simultaneously across
   all blocks with failure probability `≤ η` and hence Eq. (2) with confidence `≥ 1 - η`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder BigOperators Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.HeraldedQST10

/-! ## Section 1: Hermitian Quadratic Forms & Eq. (6) Two-Projection Anticommutator Inequality -/

private lemma star_dotProduct_eq {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (u ⬝ᵥ v) = star v ⬝ᵥ star u := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A Hermitian complex matrix is positive semidefinite iff its quadratic form has nonnegative
real part on every vector. -/
lemma posSemidef_of_herm_re_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian)
    (hquad : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) :
    A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  have him : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
    have hconj : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
      rw [star_dotProduct_eq, star_star, Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec,
        dotProduct_comm]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.le_def.mpr ⟨hquad x, him.symm⟩

/-- Helper: trace of `Mᴴ * M` vanishes iff `M = 0`. -/
private lemma eq_zero_of_conjTranspose_mul_self_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : Mᴴ * M = 0) : M = 0 := by
  have htr : (Mᴴ * M).trace.re = 0 := by rw [hM, Matrix.trace_zero, Complex.zero_re]
  have hsum : ∑ i : ι, ∑ j : ι, Complex.normSq (M j i) = 0 := by
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  ext j i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
    hi j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hj

/-- Helper: for PSD `A` and PSD `B`, `0 ≤ (A * B).trace.re`. -/
lemma trace_re_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let V : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hA.isHermitian.eigenvalues
  have hspec : A = V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  have htr : (A * B).trace = ∑ i : ι, (ev i : ℂ) * (Vᴴ * B * V) i i := by
    calc (A * B).trace
        = (V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ * B).trace := by rw [hspec]
      _ = (Vᴴ * B * (V * Matrix.diagonal (fun i => (ev i : ℂ)))).trace := by
          rw [Matrix.mul_assoc (V * Matrix.diagonal (fun i => (ev i : ℂ))) Vᴴ B,
            Matrix.trace_mul_comm]
      _ = (Matrix.diagonal (fun i => (ev i : ℂ)) * (Vᴴ * B * V)).trace := by
          rw [← Matrix.mul_assoc (Vᴴ * B) V, Matrix.trace_mul_comm]
      _ = ∑ i : ι, (ev i : ℂ) * (Vᴴ * B * V) i i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  have hB' : (Vᴴ * B * V).PosSemidef := hB.conjTranspose_mul_mul_same V
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdiag : (0 : ℂ) ≤ (Vᴴ * B * V) i i := hB'.diag_nonneg
  exact mul_nonneg (hA.eigenvalues_nonneg i) (Complex.le_def.mp hdiag).1

/-- For any two orthogonal projections `P, Q`, `P * Q * P` is PSD and bounded above by `1`,
so all of its eigenvalues lie in `[0, 1]`. -/
theorem projection_sandwich_eigenvalues_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P)
    (hQh : Qᴴ = Q) (hQ2 : Q * Q = Q) :
    have hPQP_psd : (P * Q * P).PosSemidef := by
      have h1 : P * Q * P = (Q * P)ᴴ * (Q * P) := by
        calc P * Q * P = P * (Q * Q) * P := by rw [hQ2]
          _ = P * Q * (Q * P) := by simp only [Matrix.mul_assoc]
          _ = (Q * P)ᴴ * (Q * P) := by rw [Matrix.conjTranspose_mul, hPh, hQh]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (Q * P)
    ∀ i : ι, 0 ≤ hPQP_psd.isHermitian.eigenvalues i ∧ hPQP_psd.isHermitian.eigenvalues i ≤ 1 := by
  intro hPQP_psd i
  refine ⟨hPQP_psd.eigenvalues_nonneg i, ?_⟩
  have hle1 : (1 - P * Q * P).PosSemidef := by
    have h1 : 1 - P * Q * P = (1 - P)ᴴ * (1 - P) + ((1 - Q) * P)ᴴ * ((1 - Q) * P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh, hPh]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
        hP2]
      have hQ2' : Q * (Q * P) = Q * P := by rw [← Matrix.mul_assoc, hQ2]
      rw [hQ2']
      abel
    rw [h1]
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 - P)).add
      (Matrix.posSemidef_conjTranspose_mul_self ((1 - Q) * P))
  let V : Matrix ι ι ℂ := (hPQP_psd.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hPQP_psd.isHermitian.eigenvalues
  have hV'V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hPQP_psd.isHermitian.eigenvectorUnitary.2
  have hspec : P * Q * P = V * Matrix.diagonal (fun j => (ev j : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hPQP_psd.isHermitian.spectral_theorem
  have hdiag_psd : (Matrix.diagonal (fun j => ((1 - ev j : ℝ) : ℂ))).PosSemidef := by
    have hconj : Vᴴ * (1 - P * Q * P) * V = Matrix.diagonal (fun j => ((1 - ev j : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hV'V]
      conv_lhs => rhs; rw [hspec]
      have h2 : Vᴴ * (V * Matrix.diagonal (fun j => (ev j : ℂ)) * Vᴴ) * V =
          Matrix.diagonal (fun j => (ev j : ℂ)) := by
        calc Vᴴ * (V * Matrix.diagonal (fun j => (ev j : ℂ)) * Vᴴ) * V
            = (Vᴴ * V) * Matrix.diagonal (fun j => (ev j : ℂ)) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j => (ev j : ℂ)) := by rw [hV'V, Matrix.one_mul, Matrix.mul_one]
      rw [h2]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      · simp [Matrix.sub_apply, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    rw [← hconj]
    exact hle1.conjTranspose_mul_mul_same V
  have hge := (Matrix.posSemidef_diagonal_iff.mp hdiag_psd) i
  have hre := (Complex.le_def.mp hge).1
  simp only [Complex.zero_re, Complex.ofReal_re] at hre
  linarith

/-- **Eq. (6) of arXiv:1002.3839v2 (Operator-Level Anticommutator Inequality, p. 3)**:
For any two finite-dimensional orthogonal projections `P, Q : Matrix ι ι ℂ` (`Pᴴ = P`, `P² = P`,
`Qᴴ = Q`, `Q² = Q`) and any `γ ≥ 0` such that every non-unit eigenvalue `λ ≠ 1` of `P * Q * P`
satisfies `λ ≤ γ²`, the exact matrix operator inequality
`[P, Q]_+ = P Q + Q P ≥ -γ (P + Q)`
holds, i.e., `(P * Q + Q * P + γ • (P + Q)).PosSemidef`. -/
theorem anticommutator_posSemidef_of_projection_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P)
    (hQh : Qᴴ = Q) (hQ2 : Q * Q = Q)
    (hPQP : (P * Q * P).IsHermitian) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ i : ι, hPQP.eigenvalues i ≠ 1 → hPQP.eigenvalues i ≤ γ ^ 2) :
    (P * Q + Q * P + (γ : ℂ) • (P + Q)).PosSemidef := by
  let V : Matrix ι ι ℂ := (hPQP.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hPQP.eigenvalues
  have hV'V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hPQP.eigenvectorUnitary.2
  have hVV' : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hPQP.eigenvectorUnitary.2
  have hspec : P * Q * P = V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hPQP.spectral_theorem
  -- Spectral projector `R` onto the eigenvalue-1 eigenspace `ran(P) ∩ ran(Q)` of `P Q P`:
  let chi1 : ι → ℂ := fun i => if ev i = 1 then 1 else 0
  let R : Matrix ι ι ℂ := V * Matrix.diagonal chi1 * Vᴴ
  have hRh : Rᴴ = R := by
    dsimp only [R]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Pi.star_apply, chi1]; split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hR2 : R * R = R := by
    dsimp only [R]
    calc V * Matrix.diagonal chi1 * Vᴴ * (V * Matrix.diagonal chi1 * Vᴴ)
        = V * Matrix.diagonal chi1 * (Vᴴ * V) * Matrix.diagonal chi1 * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal chi1 * Matrix.diagonal chi1) * Vᴴ := by
          rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal chi1 * Vᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, chi1]; split_ifs <;> simp
          · simp [Matrix.diagonal_apply_ne _ hij]
  have hPQPR : P * Q * P * R = R := by
    rw [hspec]; dsimp only [R]
    calc V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ * (V * Matrix.diagonal chi1 * Vᴴ)
        = V * Matrix.diagonal (fun i => (ev i : ℂ)) * (Vᴴ * V) * Matrix.diagonal chi1 * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal chi1) * Vᴴ := by
          rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal chi1 * Vᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, chi1]
            split_ifs with h1
            · rw [h1]; simp
            · simp
          · simp [Matrix.diagonal_apply_ne _ hij]
  -- Deduce `P R = R P = R` and `Q R = R Q = R`:
  have hPR : P * R = R := by
    calc P * R = P * (P * Q * P * R) := by rw [hPQPR]
      _ = (P * P) * Q * P * R := by simp only [Matrix.mul_assoc]
      _ = P * Q * P * R := by rw [hP2]
      _ = R := hPQPR
  have hRP : R * P = R := by
    have h := congrArg Matrix.conjTranspose hPR
    rwa [Matrix.conjTranspose_mul, hRh, hPh] at h
  have hQR : Q * R = R := by
    have h0 : ((1 - Q) * R)ᴴ * ((1 - Q) * R) = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hRh, hQh]
      calc R * (1 - Q) * ((1 - Q) * R)
          = R * ((1 - Q) * (1 - Q)) * R := by simp only [Matrix.mul_assoc]
        _ = R * (1 - Q) * R := by
            have h1Q : (1 - Q) * (1 - Q) = 1 - Q := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ2]; abel
            rw [h1Q]
        _ = R * R - R * Q * R := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        _ = R - R * (P * Q * P * R) := by
            rw [hR2]
            have hRQR : R * (P * Q * P * R) = R * Q * R := by
              calc R * (P * Q * P * R) = (R * P) * Q * (P * R) := by simp only [Matrix.mul_assoc]
                _ = R * Q * R := by rw [hRP, hPR]
            rw [hRQR]
        _ = 0 := by rw [hPQPR, hR2, sub_self]
    have h1Q0 : (1 - Q) * R = 0 := eq_zero_of_conjTranspose_mul_self_eq_zero h0
    rw [Matrix.sub_mul, Matrix.one_mul] at h1Q0
    exact (sub_eq_zero.mp h1Q0).symm
  have hRQ : R * Q = R := by
    have h := congrArg Matrix.conjTranspose hQR
    rwa [Matrix.conjTranspose_mul, hRh, hQh] at h
  -- Define deflated projections `P' = P - R`, `Q' = Q - R`:
  let P' : Matrix ι ι ℂ := P - R
  let Q' : Matrix ι ι ℂ := Q - R
  have hP'h : P'ᴴ = P' := by dsimp only [P']; rw [Matrix.conjTranspose_sub, hPh, hRh]
  have hQ'h : Q'ᴴ = Q' := by dsimp only [Q']; rw [Matrix.conjTranspose_sub, hQh, hRh]
  have hP'2 : P' * P' = P' := by
    dsimp only [P']; simp only [Matrix.sub_mul, Matrix.mul_sub, hP2, hPR, hRP, hR2]; abel
  have hQ'2 : Q' * Q' = Q' := by
    dsimp only [Q']; simp only [Matrix.sub_mul, Matrix.mul_sub, hQ2, hQR, hRQ, hR2]; abel
  have hP'Q'P' : P' * Q' * P' = P * Q * P - R := by
    dsimp only [P', Q']
    have h1 : (P - R) * (Q - R) = P * Q - R := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, hPR, hRQ, hR2]; abel
    rw [h1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hRP, hR2]
    have hPQR : P * Q * R = R := by rw [Matrix.mul_assoc, hQR, hPR]
    rw [hPQR]; abel
  -- Operator upper bound `P' Q' P' ≤ γ² • 1`:
  have hbound_op : (((γ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - P' * Q' * P').PosSemidef := by
    have hdiag_eq : ((γ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - P' * Q' * P' =
        V * Matrix.diagonal (fun i => ((γ ^ 2 - (if ev i = 1 then 0 else ev i) : ℝ) : ℂ)) * Vᴴ := by
      rw [hP'Q'P', hspec]; dsimp only [R]
      have hdiag_const : Matrix.diagonal (fun _ : ι => ((γ ^ 2 : ℝ) : ℂ)) =
          ((γ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext a b; by_cases h : a = b <;> simp [h]
      have h1V : ((γ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
          V * Matrix.diagonal (fun _ : ι => ((γ ^ 2 : ℝ) : ℂ)) * Vᴴ := by
        rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV']
      rw [h1V, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, chi1]
        split_ifs with h1
        · rw [h1]; push_cast; ring
        · push_cast; ring
      · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hab]
    rw [hdiag_eq]
    have hd : (Matrix.diagonal (fun i =>
        ((γ ^ 2 - (if ev i = 1 then 0 else ev i) : ℝ) : ℂ))).PosSemidef := by
      refine Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.le_def.mpr ⟨?_, rfl⟩
      simp only [Complex.zero_re, Complex.ofReal_re]
      split_ifs with h1
      · nlinarith [sq_nonneg γ]
      · linarith [hγ i h1]
    simpa only [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same V
  -- Split `P Q + Q P + γ (P + Q) = (2 + 2γ) R + (P' Q' + Q' P' + γ (P' + Q'))`:
  have hsplit : P * Q + Q * P + (γ : ℂ) • (P + Q) =
      (((2 + 2 * γ : ℝ) : ℂ) • R) + (P' * Q' + Q' * P' + (γ : ℂ) • (P' + Q')) := by
    have hPQ' : P' * Q' = P * Q - R := by
      dsimp only [P', Q']; simp only [Matrix.sub_mul, Matrix.mul_sub, hPR, hRQ, hR2]; abel
    have hQP' : Q' * P' = Q * P - R := by
      dsimp only [P', Q']; simp only [Matrix.sub_mul, Matrix.mul_sub, hQR, hRP, hR2]; abel
    rw [hPQ', hQP']
    dsimp only [P', Q']
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hsplit]
  have hR_psd : (((2 + 2 * γ : ℝ) : ℂ) • R).PosSemidef := by
    have hR0 : R.PosSemidef := by
      have h1 : R = Rᴴ * R := by rw [hRh, hR2]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self R
    exact hR0.smul (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith, rfl⟩)
  refine hR_psd.add (posSemidef_of_herm_re_quad ?_ ?_)
  · -- Hermiticity of `P' Q' + Q' P' + γ (P' + Q')`:
    show (P' * Q' + Q' * P' + (γ : ℂ) • (P' + Q'))ᴴ = P' * Q' + Q' * P' + (γ : ℂ) • (P' + Q')
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      hP'h, hQ'h, Complex.star_def, Complex.conj_ofReal, add_comm (Q' * P')]
  · -- Quadratic form nonnegativity via Cauchy–Schwarz + AM–GM:
    intro x
    let u : ι → ℂ := P' *ᵥ x
    let w : ι → ℂ := Q' *ᵥ x
    have hPu : P' *ᵥ u = u := by dsimp only [u]; rw [Matrix.mulVec_mulVec, hP'2]
    have hnorm_u : (star x ⬝ᵥ (P' *ᵥ x)).re = ∑ i : ι, Complex.normSq (u i) := by
      have h1 : star x ⬝ᵥ (P' *ᵥ x) = star u ⬝ᵥ u := by
        dsimp only [u]
        calc star x ⬝ᵥ (P' *ᵥ x) = star x ⬝ᵥ ((P' * P') *ᵥ x) := by rw [hP'2]
          _ = star x ⬝ᵥ (P' *ᵥ (P' *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
          _ = (star x ᵥ* P'ᴴ) ⬝ᵥ (P' *ᵥ x) := by rw [Matrix.dotProduct_mulVec, hP'h]
          _ = star (P' *ᵥ x) ⬝ᵥ (P' *ᵥ x) := by rw [Matrix.star_mulVec]
      rw [h1]; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have hnorm_w : (star x ⬝ᵥ (Q' *ᵥ x)).re = ∑ i : ι, Complex.normSq (w i) := by
      have h1 : star x ⬝ᵥ (Q' *ᵥ x) = star w ⬝ᵥ w := by
        dsimp only [w]
        calc star x ⬝ᵥ (Q' *ᵥ x) = star x ⬝ᵥ ((Q' * Q') *ᵥ x) := by rw [hQ'2]
          _ = star x ⬝ᵥ (Q' *ᵥ (Q' *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
          _ = (star x ᵥ* Q'ᴴ) ⬝ᵥ (Q' *ᵥ x) := by rw [Matrix.dotProduct_mulVec, hQ'h]
          _ = star (Q' *ᵥ x) ⬝ᵥ (Q' *ᵥ x) := by rw [Matrix.star_mulVec]
      rw [h1]; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have hnorm_Qu : ∑ i : ι, Complex.normSq ((Q' *ᵥ u) i) ≤ γ ^ 2 * ∑ i : ι, Complex.normSq (u i) := by
      have hq := hbound_op.re_dotProduct_nonneg u
      simp only [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hq
      have huu : (star u ⬝ᵥ u).re = ∑ i : ι, Complex.normSq (u i) := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hQu : (star u ⬝ᵥ ((P' * Q' * P') *ᵥ u)).re = ∑ i : ι, Complex.normSq ((Q' *ᵥ u) i) := by
        have h1 : star u ⬝ᵥ ((P' * Q' * P') *ᵥ u) = star (Q' *ᵥ u) ⬝ᵥ (Q' *ᵥ u) := by
          calc star u ⬝ᵥ ((P' * Q' * P') *ᵥ u)
              = star u ⬝ᵥ (P' *ᵥ (Q' *ᵥ (P' *ᵥ u))) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = (star u ᵥ* P'ᴴ) ⬝ᵥ (Q' *ᵥ u) := by rw [hPu, Matrix.dotProduct_mulVec, hP'h]
            _ = star (P' *ᵥ u) ⬝ᵥ ((Q' * Q') *ᵥ u) := by rw [← Matrix.star_mulVec, hQ'2]
            _ = star u ⬝ᵥ (Q' *ᵥ (Q' *ᵥ u)) := by rw [hPu, ← Matrix.mulVec_mulVec]
            _ = (star u ᵥ* Q'ᴴ) ⬝ᵥ (Q' *ᵥ u) := by rw [Matrix.dotProduct_mulVec, hQ'h]
            _ = star (Q' *ᵥ u) ⬝ᵥ (Q' *ᵥ u) := by rw [← Matrix.star_mulVec]
        rw [h1]; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [huu, hQu] at hq
      linarith
    have hcross : (star x ⬝ᵥ ((P' * Q' + Q' * P') *ᵥ x)).re = 2 * (star (Q' *ᵥ u) ⬝ᵥ w).re := by
      have h1 : star x ⬝ᵥ ((P' * Q') *ᵥ x) = star (Q' *ᵥ u) ⬝ᵥ w := by
        dsimp only [u, w]
        calc star x ⬝ᵥ ((P' * Q') *ᵥ x)
            = star x ⬝ᵥ (P' *ᵥ ((Q' * Q') *ᵥ x)) := by rw [← Matrix.mulVec_mulVec, hQ'2]
          _ = (star x ᵥ* P'ᴴ) ⬝ᵥ (Q' *ᵥ (Q' *ᵥ x)) := by
              rw [Matrix.dotProduct_mulVec, hP'h, ← Matrix.mulVec_mulVec]
          _ = star (P' *ᵥ x) ⬝ᵥ (Q' *ᵥ (Q' *ᵥ x)) := by rw [← Matrix.star_mulVec]
          _ = (star (P' *ᵥ x) ᵥ* Q'ᴴ) ⬝ᵥ (Q' *ᵥ x) := by rw [Matrix.dotProduct_mulVec, hQ'h]
          _ = star (Q' *ᵥ (P' *ᵥ x)) ⬝ᵥ (Q' *ᵥ x) := by rw [← Matrix.star_mulVec]
      have h2 : star x ⬝ᵥ ((Q' * P') *ᵥ x) = star (star x ⬝ᵥ ((P' * Q') *ᵥ x)) := by
        rw [star_dotProduct_eq, star_star, Matrix.star_mulVec, Matrix.conjTranspose_mul, hP'h, hQ'h,
          Matrix.dotProduct_mulVec, dotProduct_comm]
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, h2, Complex.star_def, Complex.conj_re,
        h1]
      ring
    -- Cauchy–Schwarz: `((star (Q' *ᵥ u) ⬝ᵥ w).re)^2 ≤ (∑ ‖(Q' u)_i‖²) (∑ ‖w_i‖²)`:
    have hcs : ((star (Q' *ᵥ u) ⬝ᵥ w).re) ^ 2 ≤
        (∑ i : ι, Complex.normSq ((Q' *ᵥ u) i)) * (∑ i : ι, Complex.normSq (w i)) := by
      have habs : |(star (Q' *ᵥ u) ⬝ᵥ w).re| ≤ ∑ i : ι, ‖(Q' *ᵥ u) i‖ * ‖w i‖ := by
        calc |(star (Q' *ᵥ u) ⬝ᵥ w).re|
            ≤ ‖star (Q' *ᵥ u) ⬝ᵥ w‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ i : ι, ‖star ((Q' *ᵥ u) i) * w i‖ := norm_sum_le _ _
          _ = ∑ i : ι, ‖(Q' *ᵥ u) i‖ * ‖w i‖ := by
              refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
      have hsq1 : ((star (Q' *ᵥ u) ⬝ᵥ w).re) ^ 2 ≤ (∑ i : ι, ‖(Q' *ᵥ u) i‖ * ‖w i‖) ^ 2 := by
        rw [← sq_abs ((star (Q' *ᵥ u) ⬝ᵥ w).re)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun i => ‖(Q' *ᵥ u) i‖) (fun i => ‖w i‖)
      simp_rw [← Complex.normSq_eq_norm_sq] at hsq2
      exact le_trans hsq1 hsq2
    let nu : ℝ := ∑ i : ι, Complex.normSq (u i)
    let nw : ℝ := ∑ i : ι, Complex.normSq (w i)
    have hnu : 0 ≤ nu := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hnw : 0 ≤ nw := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hsq_bound : ((star (Q' *ᵥ u) ⬝ᵥ w).re) ^ 2 ≤ ((γ / 2) * (nu + nw)) ^ 2 := by
      calc ((star (Q' *ᵥ u) ⬝ᵥ w).re) ^ 2
          ≤ (∑ i : ι, Complex.normSq ((Q' *ᵥ u) i)) * nw := hcs
        _ ≤ (γ ^ 2 * nu) * nw := mul_le_mul_of_nonneg_right hnorm_Qu hnw
        _ ≤ ((γ / 2) * (nu + nw)) ^ 2 := by
            nlinarith [sq_nonneg (γ * (nu - nw))]
    have hre_ge : -((γ / 2) * (nu + nw)) ≤ (star (Q' *ᵥ u) ⬝ᵥ w).re := by
      have hbase_nn : 0 ≤ (γ / 2) * (nu + nw) := by positivity
      have habs : |(star (Q' *ᵥ u) ⬝ᵥ w).re| ≤ (γ / 2) * (nu + nw) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hbase_nn]
        exact Real.sqrt_le_sqrt hsq_bound
      exact (abs_le.mp habs).1
    have hquad_eq : (star x ⬝ᵥ ((P' * Q' + Q' * P' + (γ : ℂ) • (P' + Q')) *ᵥ x)).re =
        2 * (star (Q' *ᵥ u) ⬝ᵥ w).re + γ * (nu + nw) := by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hcross, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hnorm_u, hnorm_w]
    rw [hquad_eq]
    linarith

/-! ## Section 2: Operator-Level Parent Hamiltonian Gap (Eq. 5, pp. 3–4) -/

/-- Parent Hamiltonian `H = ∑_{j=0}^{m-1} h_j` built from `m` local orthogonal projections (p. 3). -/
def parentHamiltonian {m : ℕ} {ι : Type*} (h : Fin m → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ j : Fin m, h j

/-- Orthogonal spectral projector onto the zero-energy ground space `ker H` of a Hermitian
Hamiltonian `H` (covers both unique ground states `|Ψ⟩⟨Ψ|` and degenerate ground spaces, pp. 3–4). -/
noncomputable def groundSpaceProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : Matrix ι ι ℂ :=
  let V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  V * Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then (1 : ℂ) else 0) * Vᴴ

/-- Product of two commuting orthogonal projections is PSD (used for `|j - j'| > 1` in Eq. 5). -/
private lemma commuting_projections_mul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P)
    (hQh : Qᴴ = Q) (hQ2 : Q * Q = Q) (hcomm : P * Q = Q * P) :
    (P * Q).PosSemidef := by
  have h1 : P * Q = (P * Q)ᴴ * (P * Q) := by
    rw [Matrix.conjTranspose_mul, hPh, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hP2,
      ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, hQ2]
  rw [h1]
  exact Matrix.posSemidef_conjTranspose_mul_self (P * Q)

/-- Spectral consequence of the operator inequality `H² ≥ Δ H`:
1. Every nonzero eigenvalue `E` of `H` satisfies `Δ ≤ E`;
2. The ground-space gap operator inequality `H - Δ • (1 - P_G) ≥ 0` holds;
3. For every density matrix `ρ`, `Δ * (1 - Tr(P_G ρ).re) ≤ Tr(H ρ).re`. -/
theorem spectral_gap_and_ground_bound_of_sq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH_psd : H.PosSemidef) {Δ : ℝ}
    (hsq : (H * H - (Δ : ℂ) • H).PosSemidef) :
    let hH := hH_psd.isHermitian
    (∀ i : ι, hH.eigenvalues i ≠ 0 → Δ ≤ hH.eigenvalues i) ∧
    (H - (Δ : ℂ) • (1 - groundSpaceProjector hH)).PosSemidef ∧
    (∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → ρ.trace = 1 →
      Δ * (1 - (groundSpaceProjector hH * ρ).trace.re) ≤ (H * ρ).trace.re) := by
  intro hH
  let V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hH.eigenvalues
  have hV'V : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hVV' : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : H = V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hH2 : H * H = V * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
    rw [hspec]
    calc V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ * (V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ)
        = V * Matrix.diagonal (fun i => (ev i : ℂ)) * (Vᴴ * V) * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ))) * Vᴴ := by
          rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq]; push_cast; ring
          · simp [Matrix.diagonal_apply_ne _ hij]
  have hdiag_sq : (Matrix.diagonal (fun i => ((ev i ^ 2 - Δ * ev i : ℝ) : ℂ))).PosSemidef := by
    have hconj : Vᴴ * (H * H - (Δ : ℂ) • H) * V =
        Matrix.diagonal (fun i => ((ev i ^ 2 - Δ * ev i : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      have h1 : Vᴴ * (H * H) * V = Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) := by
        rw [hH2]
        calc Vᴴ * (V * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Vᴴ) * V
            = (Vᴴ * V) * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) := by rw [hV'V, Matrix.one_mul, Matrix.mul_one]
      have h2 : Vᴴ * H * V = Matrix.diagonal (fun i => (ev i : ℂ)) := by
        rw [hspec]
        calc Vᴴ * (V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ) * V
            = (Vᴴ * V) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (ev i : ℂ)) := by rw [hV'V, Matrix.one_mul, Matrix.mul_one]
      rw [h1, h2]
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          smul_eq_mul]; push_cast; ring
      · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]
    rw [← hconj]
    exact hsq.conjTranspose_mul_mul_same V
  have hgap : ∀ i : ι, ev i ≠ 0 → Δ ≤ ev i := by
    intro i hne
    have hge := (Complex.le_def.mp ((Matrix.posSemidef_diagonal_iff.mp hdiag_sq) i)).1
    simp only [Complex.zero_re, Complex.ofReal_re] at hge
    have hpos : 0 < ev i := lt_of_le_of_ne (hH_psd.eigenvalues_nonneg i) (Ne.symm hne)
    nlinarith
  have hop : (H - (Δ : ℂ) • (1 - groundSpaceProjector hH)).PosSemidef := by
    have heq : H - (Δ : ℂ) • (1 - groundSpaceProjector hH) =
        V * Matrix.diagonal (fun i => ((ev i - (if ev i = 0 then 0 else Δ) : ℝ) : ℂ)) * Vᴴ := by
      have h1V : (1 : Matrix ι ι ℂ) = V * Matrix.diagonal (fun _ : ι => (1 : ℂ)) * Vᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hVV']
      conv_lhs => arg 1; rw [hspec]
      conv_lhs => arg 2; arg 2; arg 1; rw [h1V]
      dsimp only [groundSpaceProjector, V, ev]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        split_ifs with h0
        · rw [h0]; push_cast; ring
        · push_cast; ring
      · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.one_apply_ne hij]
    rw [heq]
    have hd : (Matrix.diagonal (fun i =>
        ((ev i - (if ev i = 0 then 0 else Δ) : ℝ) : ℂ))).PosSemidef := by
      refine Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.le_def.mpr ⟨?_, rfl⟩
      simp only [Complex.zero_re, Complex.ofReal_re]
      split_ifs with h0
      · rw [h0]; norm_num
      · linarith [hgap i h0]
    simpa only [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same V
  refine ⟨hgap, hop, fun ρ hρ hρtr => ?_⟩
  have hnn := trace_re_mul_nonneg_of_posSemidef hop hρ
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, hρtr] at hnn
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.one_re] at hnn
  linarith

/-- **Eq. (5) + Eq. (6) of arXiv:1002.3839v2 (Open-Chain Operator Gap Theorem, pp. 3–4)**:
Let `h : Fin m → Matrix ι ι ℂ` be `m` orthogonal projections such that non-adjacent terms commute
(`|i - j| > 1 → h_i h_j = h_j h_i`) and every adjacent pair `(j, j+1)` has all non-unit eigenvalues
of `h_j h_{j+1} h_j` bounded by `γ²` (`γ ≥ 0`). Then `H = ∑_j h_j` satisfies:
1. `H.PosSemidef`;
2. `H² - (1 - 2γ) H ≥ 0` (`Matrix.PosSemidef`);
3. Every nonzero eigenvalue `E` of `H` satisfies `E ≥ 1 - 2γ`;
4. For every density matrix `ρ` (`ρ ≥ 0`, `Tr ρ = 1`),
   `(1 - 2γ)(1 - Tr(P_G ρ).re) ≤ Tr(H ρ).re`. -/
theorem parentHamiltonian_gap_and_ground_bound {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Fin m → Matrix ι ι ℂ)
    (hHerm : ∀ j, (h j)ᴴ = h j) (hProj : ∀ j, h j * h j = h j)
    (hComm : ∀ i j : Fin m, i.val + 1 < j.val → h i * h j = h j * h i)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hSpec : ∀ (j : Fin m) (hj : j.val + 1 < m),
      have hH : (h j * h ⟨j.val + 1, hj⟩ * h j).IsHermitian := by
        show (h j * h ⟨j.val + 1, hj⟩ * h j)ᴴ = h j * h ⟨j.val + 1, hj⟩ * h j
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHerm, hHerm, Matrix.mul_assoc]
      ∀ k : ι, hH.eigenvalues k ≠ 1 → hH.eigenvalues k ≤ γ ^ 2) :
    let H := parentHamiltonian h
    have hH_psd : H.PosSemidef := by
      refine Matrix.posSemidef_sum Finset.univ fun j _ => ?_
      have h1 : h j = (h j)ᴴ * h j := by rw [hHerm j, hProj j]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (h j)
    (H * H - ((1 - 2 * γ : ℝ) : ℂ) • H).PosSemidef ∧
    (∀ k : ι, hH_psd.isHermitian.eigenvalues k ≠ 0 → 1 - 2 * γ ≤ hH_psd.isHermitian.eigenvalues k) ∧
    (∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → ρ.trace = 1 →
      (1 - 2 * γ) * (1 - (groundSpaceProjector hH_psd.isHermitian * ρ).trace.re) ≤
        (H * ρ).trace.re) := by
  intro H hH_psd
  have hProj_psd : ∀ j : Fin m, (h j).PosSemidef := fun j => by
    have h1 : h j = (h j)ᴴ * h j := by rw [hHerm j, hProj j]
    rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (h j)
  -- Express `H * H - (1 - 2γ) H` as a sum of PSD terms:
  -- 1) adjacent anticommutator terms `[h_j, h_{j+1}]_+ + γ (h_j + h_{j+1}) ≥ 0`;
  -- 2) non-adjacent commuting products `h_i * h_j ≥ 0` (`|i - j| > 1`);
  -- 3) boundary deficit `γ * (h_0 + h_{m-1}) ≥ 0` (from `2 H - ∑_{j=0}^{m-2} (h_j + h_{j+1})`).
  have hsq : (H * H - ((1 - 2 * γ : ℝ) : ℂ) • H).PosSemidef := by
    let adjTerm : Fin m → Matrix ι ι ℂ := fun j =>
      if hj : j.val + 1 < m then
        h j * h ⟨j.val + 1, hj⟩ + h ⟨j.val + 1, hj⟩ * h j + (γ : ℂ) • (h j + h ⟨j.val + 1, hj⟩)
      else 0
    have hadj_psd : (∑ j : Fin m, adjTerm j).PosSemidef := by
      refine Matrix.posSemidef_sum Finset.univ fun j _ => ?_
      dsimp only [adjTerm]
      split_ifs with hj
      · have hH : (h j * h ⟨j.val + 1, hj⟩ * h j).IsHermitian := by
          show (h j * h ⟨j.val + 1, hj⟩ * h j)ᴴ = h j * h ⟨j.val + 1, hj⟩ * h j
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHerm, hHerm, Matrix.mul_assoc]
        exact anticommutator_posSemidef_of_projection_spectrum (hHerm j) (hProj j)
          (hHerm ⟨j.val + 1, hj⟩) (hProj ⟨j.val + 1, hj⟩) hH hγ0 (hSpec j hj)
      · exact Matrix.PosSemidef.zero
    let nonAdjTerm : Fin m × Fin m → Matrix ι ι ℂ := fun p =>
      if p.1.val + 1 < p.2.val ∨ p.2.val + 1 < p.1.val then h p.1 * h p.2 else 0
    have hnonAdj_psd : (∑ p : Fin m × Fin m, nonAdjTerm p).PosSemidef := by
      refine Matrix.posSemidef_sum Finset.univ fun p _ => ?_
      dsimp only [nonAdjTerm]
      split_ifs with hp
      · rcases hp with hlt | hgt
        · exact commuting_projections_mul_posSemidef (hHerm p.1) (hProj p.1) (hHerm p.2) (hProj p.2)
            (hComm p.1 p.2 hlt)
        · exact commuting_projections_mul_posSemidef (hHerm p.1) (hProj p.1) (hHerm p.2) (hProj p.2)
            (hComm p.2 p.1 hgt).symm
      · exact Matrix.PosSemidef.zero
    -- Telescoping boundary excess `2 • H - ∑_{j < m-1} (h_j + h_{j+1})`:
    let bdryTerm : Fin m → Matrix ι ι ℂ := fun j =>
      ((if j.val = 0 then (1 : ℂ) else 0) + (if j.val + 1 = m then (1 : ℂ) else 0)) • h j
    have hbdry_psd : ((γ : ℂ) • ∑ j : Fin m, bdryTerm j).PosSemidef := by
      refine (Matrix.posSemidef_sum Finset.univ fun j _ => ?_).smul (Complex.le_def.mpr ⟨hγ0, rfl⟩)
      dsimp only [bdryTerm]
      have hnn : (0 : ℂ) ≤ (if j.val = 0 then (1 : ℂ) else 0) + (if j.val + 1 = m then (1 : ℂ) else 0) := by
        split_ifs <;> exact Complex.le_def.mpr ⟨by norm_num, by simp⟩
      exact (hProj_psd j).smul hnn
    -- Algebraic identity: `H * H - (1 - 2γ) H = ∑ adjTerm + ∑ nonAdjTerm + γ ∑ bdryTerm`:
    have halg : H * H - ((1 - 2 * γ : ℝ) : ℂ) • H =
        (∑ j : Fin m, adjTerm j) + (∑ p : Fin m × Fin m, nonAdjTerm p) +
          (γ : ℂ) • (∑ j : Fin m, bdryTerm j) := by
      -- First expand `H * H = H + ∑_{j<m-1} (h_j h_{j+1} + h_{j+1} h_j) + ∑ nonAdjTerm`:
      have hH2_split : H * H = H +
          (∑ j : Fin m, if hj : j.val + 1 < m then h j * h ⟨j.val + 1, hj⟩ + h ⟨j.val + 1, hj⟩ * h j else 0) +
          (∑ p : Fin m × Fin m, nonAdjTerm p) := by
        have hexp : H * H = ∑ p : Fin m × Fin m, h p.1 * h p.2 := by
          dsimp only [H, parentHamiltonian]
          rw [Matrix.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Matrix.mul_sum _ _ _
        rw [hexp]
        have hdiag : ∑ p : Fin m × Fin m, (if p.1 = p.2 then h p.1 * h p.2 else 0) = H := by
          rw [Fintype.sum_prod_type]
          dsimp only [H, parentHamiltonian]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [hProj i]
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hsup : ∑ p : Fin m × Fin m, (if p.1.val + 1 = p.2.val then h p.1 * h p.2 else 0) =
            ∑ j : Fin m, if hj : j.val + 1 < m then h j * h ⟨j.val + 1, hj⟩ else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val + 1 < m
          · simp only [hi, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
            · simp
            · intro j _ hj; simp [show i.val + 1 ≠ j.val from fun h => hj (Fin.ext h.symm)]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [hi, ↓reduceDIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : i.val + 1 ≠ j.val := by omega
            simp [hne]
        have hsub : ∑ p : Fin m × Fin m, (if p.2.val + 1 = p.1.val then h p.1 * h p.2 else 0) =
            ∑ j : Fin m, if hj : j.val + 1 < m then h ⟨j.val + 1, hj⟩ * h j else 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val + 1 < m
          · simp only [hj, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
            · simp
            · intro i _ hi; simp [show j.val + 1 ≠ i.val from fun h => hi (Fin.ext h.symm)]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [hj, ↓reduceDIte]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : j.val + 1 ≠ i.val := by omega
            simp [hne]
        have hsum_adj : (∑ j : Fin m, if hj : j.val + 1 < m then h j * h ⟨j.val + 1, hj⟩ + h ⟨j.val + 1, hj⟩ * h j else 0) =
            (∑ j : Fin m, if hj : j.val + 1 < m then h j * h ⟨j.val + 1, hj⟩ else 0) +
            (∑ j : Fin m, if hj : j.val + 1 < m then h ⟨j.val + 1, hj⟩ * h j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        rw [← hdiag, hsum_adj, ← hsup, ← hsub]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rcases p with ⟨p1, p2⟩
        dsimp only [nonAdjTerm]
        by_cases h1 : p1 = p2
        · subst h1
          have h2 : ¬ p1.val + 1 = p1.val := by omega
          have h3 : ¬ (p1.val + 1 < p1.val ∨ p1.val + 1 < p1.val) := by omega
          simp only [h2, h3, ↓reduceIte, add_zero]
        · by_cases h2 : p1.val + 1 = p2.val
          · have h3 : ¬ p2.val + 1 = p1.val := by omega
            simp only [h1, h2, h3, ↓reduceIte, add_zero, zero_add]
            split_ifs with h
            · omega
            · rw [add_zero]
          · by_cases h3 : p2.val + 1 = p1.val
            · simp only [h1, h2, h3, ↓reduceIte, zero_add]
              split_ifs with h
              · omega
              · rw [add_zero]
            · have h4 : p1.val + 1 < p2.val ∨ p2.val + 1 < p1.val := by
                have hne : p1.val ≠ p2.val := fun h => h1 (Fin.ext h)
                omega
              simp only [h4, h1, h2, h3, ↓reduceIte, zero_add]
      -- Telescoping sum: `(∑_{j<m-1} (h_j + h_{j+1})) + ∑ bdryTerm = 2 • H`:
      have htele : (∑ j : Fin m, if hj : j.val + 1 < m then h j + h ⟨j.val + 1, hj⟩ else 0) +
          (∑ j : Fin m, bdryTerm j) = (2 : ℂ) • H := by
        have hshift : (∑ j : Fin m, if hj : j.val + 1 < m then h ⟨j.val + 1, hj⟩ else 0) =
            ∑ j : Fin m, if j.val = 0 then 0 else h j := by
          have hfilt1 : (∑ j : Fin m, if hj : j.val + 1 < m then h ⟨j.val + 1, hj⟩ else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val + 1 < m),
                if hj : j.val + 1 < m then h ⟨j.val + 1, hj⟩ else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
          have hfilt2 : (∑ j : Fin m, if j.val = 0 then (0 : Matrix ι ι ℂ) else h j) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.val), h j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => by
              by_cases h0 : j.val = 0
              · simp [h0]
              · have hlt : 0 < j.val := by omega
                simp [h0, hlt]
          rw [hfilt1, hfilt2]
          refine Finset.sum_bij (fun j hj => ⟨j.val + 1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro j hj; simp [Finset.mem_filter]
          · intro j₁ _ j₂ _ hEq; apply Fin.ext; have := congrArg Fin.val hEq; dsimp only at this; omega
          · intro k hk
            have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2
            refine ⟨⟨k.val - 1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · apply Fin.ext; dsimp only; omega
          · intro j hj; have hlt : j.val + 1 < m := (Finset.mem_filter.mp hj).2
            simp [hlt]
        have hsplit_adj : (∑ j : Fin m, if hj : j.val + 1 < m then h j + h ⟨j.val + 1, hj⟩ else 0) =
            (∑ j : Fin m, if j.val + 1 < m then h j else 0) +
            (∑ j : Fin m, if hj : j.val + 1 < m then h ⟨j.val + 1, hj⟩ else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        rw [hsplit_adj, hshift]
        dsimp only [H, parentHamiltonian, bdryTerm]
        rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjm : j.val < m := j.isLt
        ext a b
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> first | omega | (simp only [Matrix.zero_apply]; ring) | ring
      -- Split `∑ adjTerm` and combine with `hH2_split` and `htele`:
      have hadj_split : (∑ j : Fin m, adjTerm j) =
          (∑ j : Fin m, if hj : j.val + 1 < m then h j * h ⟨j.val + 1, hj⟩ + h ⟨j.val + 1, hj⟩ * h j else 0) +
          (γ : ℂ) • (∑ j : Fin m, if hj : j.val + 1 < m then h j + h ⟨j.val + 1, hj⟩ else 0) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [adjTerm]; split_ifs <;> simp
      rw [hH2_split, hadj_split]
      have hcomb : (γ : ℂ) • (∑ j : Fin m, if hj : j.val + 1 < m then h j + h ⟨j.val + 1, hj⟩ else 0) +
          (γ : ℂ) • (∑ j : Fin m, bdryTerm j) = ((2 * γ : ℝ) : ℂ) • H := by
        rw [← smul_add, htele, smul_smul]; push_cast; rw [mul_comm]
      calc H + (∑ j : Fin m, if hj : j.val + 1 < m then h j * h ⟨j.val + 1, hj⟩ + h ⟨j.val + 1, hj⟩ * h j else 0) +
              (∑ p : Fin m × Fin m, nonAdjTerm p) - ((1 - 2 * γ : ℝ) : ℂ) • H
          = (∑ j : Fin m, if hj : j.val + 1 < m then h j * h ⟨j.val + 1, hj⟩ + h ⟨j.val + 1, hj⟩ * h j else 0) +
              (∑ p : Fin m × Fin m, nonAdjTerm p) + ((2 * γ : ℝ) : ℂ) • H := by
            ext a b
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
              Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
            ring
        _ = (∑ j : Fin m, if hj : j.val + 1 < m then h j * h ⟨j.val + 1, hj⟩ + h ⟨j.val + 1, hj⟩ * h j else 0) +
              (∑ p : Fin m × Fin m, nonAdjTerm p) +
              ((γ : ℂ) • (∑ j : Fin m, if hj : j.val + 1 < m then h j + h ⟨j.val + 1, hj⟩ else 0) +
               (γ : ℂ) • (∑ j : Fin m, bdryTerm j)) := by rw [hcomb]
        _ = _ := by abel
    rw [halg]
    exact (hadj_psd.add hnonAdj_psd).add hbdry_psd
  have hspec_res := spectral_gap_and_ground_bound_of_sq_ge hH_psd hsq
  exact ⟨hsq, hspec_res.1, hspec_res.2.2⟩

/-! ## Section 3: Matrix-Level Local Trace-Norm Propagation & End-to-End Certificate (Eqs. 1–2) -/

/-- For any orthogonal projection `P` (`Pᴴ = P`, `P² = P`) and any matrices `ρ, σ`,
`|Tr(P ρ).re - Tr(P σ).re| ≤ ‖ρ - σ‖_tr` using Qatlib's `Matrix.traceNorm` (Eq. 1 → p. 3). -/
theorem projection_trace_diff_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P ρ σ : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P) :
    |(P * ρ).trace.re - (P * σ).trace.re| ≤ (ρ - σ).traceNorm := by
  have hPstar : IsStarProjection P := ⟨hP2, hPh⟩
  have hLip : ‖P‖ ≤ 1 := hPstar.norm_le
  have hAbs : ‖(P * (ρ - σ)).trace‖ ≤ (ρ - σ).traceNorm := calc
    ‖(P * (ρ - σ)).trace‖ ≤ (P * (ρ - σ)).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖P‖ * (ρ - σ).traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ 1 * (ρ - σ).traceNorm := mul_le_mul_of_nonneg_right hLip (Matrix.traceNorm_nonneg _)
    _ = (ρ - σ).traceNorm := one_mul _
  have hre : |(P * (ρ - σ)).trace.re| ≤ (ρ - σ).traceNorm :=
    (Complex.abs_re_le_norm _).trans hAbs
  rwa [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hre

/-- **End-to-End Matrix-Level H-MPS Fidelity Certificate (`Eqs. 1–2, 5–6`, pp. 2–3)**:
Given a global density matrix `ρ`, local parent-Hamiltonian projections `h : Fin m → Matrix ι ι ℂ`
satisfying non-adjacent commutativity and adjacent spectral bound `γ < 1/2`, and local block
tomographic estimates `σ_loc j` within trace-norm error `(ρ_loc j - σ_loc j).traceNorm ≤ ε j`
(compatible with `Tr(h_j ρ) = Tr(h_loc j ρ_loc j)`), the ground-space overlap `F² = Tr(P_G ρ).re`
and fidelity `F = √(Tr(P_G ρ).re)` satisfy exact Eq. (2):
`1 - τ ≤ Tr(P_G ρ).re` and `√(1 - τ) ≤ √(Tr(P_G ρ).re)`. -/
theorem hmps_matrix_fidelity_certificate {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ι_loc : Fin m → Type*} [∀ j, Fintype (ι_loc j)] [∀ j, DecidableEq (ι_loc j)]
    (h : Fin m → Matrix ι ι ℂ)
    (hHerm : ∀ j, (h j)ᴴ = h j) (hProj : ∀ j, h j * h j = h j)
    (hComm : ∀ i j : Fin m, i.val + 1 < j.val → h i * h j = h j * h i)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_lt : 2 * γ < 1)
    (hSpec : ∀ (j : Fin m) (hj : j.val + 1 < m),
      have hH : (h j * h ⟨j.val + 1, hj⟩ * h j).IsHermitian := by
        show (h j * h ⟨j.val + 1, hj⟩ * h j)ᴴ = h j * h ⟨j.val + 1, hj⟩ * h j
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHerm, hHerm, Matrix.mul_assoc]
      ∀ k : ι, hH.eigenvalues k ≠ 1 → hH.eigenvalues k ≤ γ ^ 2)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (h_loc ρ_loc σ_loc : ∀ j : Fin m, Matrix (ι_loc j) (ι_loc j) ℂ)
    (hLocHerm : ∀ j, (h_loc j)ᴴ = h_loc j) (hLocProj : ∀ j, h_loc j * h_loc j = h_loc j)
    (hCompat : ∀ j, (h j * ρ).trace = (h_loc j * ρ_loc j).trace)
    (ε : Fin m → ℝ) (hEq1 : ∀ j, (ρ_loc j - σ_loc j).traceNorm ≤ ε j) :
    have hH_psd : (parentHamiltonian h).PosSemidef := by
      refine Matrix.posSemidef_sum Finset.univ fun j _ => ?_
      have h1 : h j = (h j)ᴴ * h j := by rw [hHerm j, hProj j]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (h j)
    let Fsq := (groundSpaceProjector hH_psd.isHermitian * ρ).trace.re
    let τ := hmps_tau γ (fun j => (h_loc j * σ_loc j).trace.re) ε
    1 - τ ≤ Fsq ∧ Real.sqrt (1 - τ) ≤ Real.sqrt Fsq := by
  intro hH_psd Fsq τ
  have hgap := (parentHamiltonian_gap_and_ground_bound h hHerm hProj hComm hγ0 hSpec).2.2 ρ hρ hρtr
  have hHtr : (parentHamiltonian h * ρ).trace.re = ∑ j : Fin m, (h_loc j * ρ_loc j).trace.re := by
    unfold parentHamiltonian
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => congrArg Complex.re (hCompat j)
  rw [hHtr] at hgap
  have hlocal : ∀ j : Fin m,
      trace_norm_error_bound (h_loc j * ρ_loc j).trace.re (h_loc j * σ_loc j).trace.re (ε j) :=
    fun j => (projection_trace_diff_le_traceNorm (hLocHerm j) (hLocProj j)).trans (hEq1 j)
  have hFsq : 1 - τ ≤ Fsq := hmps_certificate_from_local hγ_lt hlocal hgap
  exact ⟨hFsq, Real.sqrt_le_sqrt hFsq⟩

/-! ## Section 4: Periodic MPS (Eq. 3), Two-Site Map `Γ_j` (Eq. 4) & Ground-State Uniqueness -/

/-- Ordered matrix product `A_0^{s_0} A_1^{s_1} ⋯ A_{n-1}^{s_{n-1}}` defining a periodic MPS
on `n` sites with local dimension `d` and bond dimension `D` (Eq. 3, p. 2). -/
def mpsProd {n d D : ℕ} (A : Fin n → Fin d → Matrix (Fin D) (Fin D) ℂ)
    (s : Fin n → Fin d) : Matrix (Fin D) (Fin D) ℂ :=
  (List.finRange n).foldl (fun (M : Matrix (Fin D) (Fin D) ℂ) j => M * A j (s j))
    (1 : Matrix (Fin D) (Fin D) ℂ)

/-- Periodic MPS state amplitude `⟨s_0, …, s_{n-1} | Ψ⟩ = Tr[A_0^{s_0} A_1^{s_1} ⋯ A_{n-1}^{s_{n-1}}]`
(Eq. 3, p. 2). -/
def mpsAmplitude {n d D : ℕ} (A : Fin n → Fin d → Matrix (Fin D) (Fin D) ℂ)
    (s : Fin n → Fin d) : ℂ :=
  (mpsProd A s).trace

/-- Two-site MPS map `Γ_j : M_D(ℂ) → (Fin d × Fin d → ℂ)` of Eq. (4) (p. 3):
`Γ_j(X)(s_L, s_R) = Tr[X A_L^{s_L} A_R^{s_R}]`. -/
def twoSiteMap {d D : ℕ} (A_L A_R : Fin d → Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) : Fin d × Fin d → ℂ :=
  fun p => (X * A_L p.1 * A_R p.2).trace

/-- Cyclic successor on `Fin n` (for `n ≥ 1`). -/
def cycNext {n : ℕ} (hn : 0 < n) (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Non-dependent `snoc` appending a single element to `Fin n → α`. -/
private def snocFun {n : ℕ} {α : Type*} (f : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then f ⟨i.val, h⟩ else x

private lemma snocFun_castSucc {n : ℕ} {α : Type*} (f : Fin n → α) (x : α) (i : Fin n) :
    snocFun f x i.castSucc = f i := by
  simp [snocFun, i.isLt]

private lemma snocFun_last {n : ℕ} {α : Type*} (f : Fin n → α) (x : α) :
    snocFun f x (Fin.last n) = x := by
  simp [snocFun]

private def snocEquiv (n : ℕ) (α : Type*) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := snocFun p.1 p.2
  invFun g := (fun i => g i.castSucc, g (Fin.last n))
  left_inv p := Prod.ext (funext fun i => snocFun_castSucc p.1 p.2 i) (snocFun_last p.1 p.2)
  right_inv g := funext fun i => by
    refine Fin.lastCases ?_ ?_ i
    · exact snocFun_last _ _
    · intro j; exact snocFun_castSucc _ _ j

/-- Helper: prefix matrix product entry expansion by induction on the chain length `k`. -/
private lemma foldl_mul_apply {k D : ℕ} (M : Fin k → Matrix (Fin D) (Fin D) ℂ) (a b : Fin D) :
    ((List.finRange k).foldl (fun (acc : Matrix (Fin D) (Fin D) ℂ) j => acc * M j)
      (1 : Matrix (Fin D) (Fin D) ℂ)) a b =
      ∑ α : Fin (k + 1) → Fin D,
        if α 0 = a ∧ α (Fin.last k) = b then ∏ j : Fin k, M j (α j.castSucc) (α j.succ) else 0 := by
  induction k generalizing b with
  | zero =>
    simp only [Fin.last_zero, Finset.univ_eq_empty, Finset.prod_empty, List.finRange_zero,
      List.foldl_nil, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, and_self]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => a)]
      · simp
      · intro α _ hα
        have hne : α 0 ≠ a := fun h => hα (funext fun i => by fin_cases i; exact h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hab, ↓reduceIte]
      refine (Finset.sum_eq_zero fun α _ => ?_).symm
      by_cases h0 : α 0 = a
      · simp [h0, hab]
      · simp [h0]
  | succ k ih =>
    have hrange : List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases hik : i < k
        · simp [List.getElem_append_left, hik]
        · have hik_eq : i = k := by simp at hi1; omega
          subst hik_eq
          simp [List.getElem_append_right, Fin.ext_iff]
    rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    rw [Matrix.mul_apply]
    simp_rw [ih (fun j : Fin k => M j.castSucc)]
    -- Reindex `(β : Fin (k + 1) → Fin D, d : Fin D)` via `snocEquiv (k + 1) (Fin D)`:
    rw [← Equiv.sum_comp (snocEquiv (k + 1) (Fin D)), Fintype.sum_prod_type]
    have hrhs : (∑ β : Fin (k + 1) → Fin D, ∑ d : Fin D,
        if snocFun β d 0 = a ∧ snocFun β d (Fin.last (k + 1)) = b then
          ∏ j : Fin (k + 1), M j (snocFun β d j.castSucc) (snocFun β d j.succ) else 0) =
        ∑ β : Fin (k + 1) → Fin D,
          if β 0 = a then
            (∏ j : Fin k, M j.castSucc (β j.castSucc) (β j.succ)) * M (Fin.last k) (β (Fin.last k)) b
          else 0 := by
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_eq_single b]
      · have h0 : snocFun β b (0 : Fin (k + 2)) = β 0 := snocFun_castSucc β b 0
        have hlast : snocFun β b (Fin.last (k + 1)) = b := snocFun_last β b
        rw [h0, hlast]
        simp only [and_true]
        by_cases hβ0 : β 0 = a
        · simp only [hβ0, ↓reduceIte, Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            have h1 : snocFun β b j.castSucc.castSucc = β j.castSucc := snocFun_castSucc β b j.castSucc
            have h2 : snocFun β b j.castSucc.succ = β j.succ := by
              have hEq : j.castSucc.succ = j.succ.castSucc := rfl
              rw [hEq]; exact snocFun_castSucc β b j.succ
            rw [h1, h2]
          · have h1 : snocFun β b (Fin.last k).castSucc = β (Fin.last k) := snocFun_castSucc β b (Fin.last k)
            have h2 : snocFun β b (Fin.last k).succ = b := by
              have hEq : (Fin.last k).succ = Fin.last (k + 1) := rfl
              rw [hEq]; exact snocFun_last β b
            rw [h1, h2]
        · simp [hβ0]
      · intro d _ hdb
        rw [snocFun_last]
        simp [hdb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    change _ = ∑ β : Fin (k + 1) → Fin D, ∑ d : Fin D,
      if snocFun β d 0 = a ∧ snocFun β d (Fin.last (k + 1)) = b then
        ∏ j : Fin (k + 1), M j (snocFun β d j.castSucc) (snocFun β d j.succ) else 0
    rw [hrhs]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (β (Fin.last k))]
    · by_cases hβ0 : β 0 = a <;> simp [hβ0]
    · intro c _ hc; simp [Ne.symm hc]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Explicit cyclic bond-index expansion of `mpsAmplitude` (Eq. 3):
`Tr(A_0^{s_0} ⋯ A_{n-1}^{s_{n-1}}) = ∑_{α : Fin n → Fin D} ∏_j (A_j^{s_j})_{α_j, α_{(j+1) mod n}}`. -/
theorem mpsAmplitude_eq_bond_sum {n d D : ℕ} (hn : 0 < n)
    (A : Fin n → Fin d → Matrix (Fin D) (Fin D) ℂ) (s : Fin n → Fin d) :
    mpsAmplitude A s =
      ∑ α : Fin n → Fin D, ∏ j : Fin n, A j (s j) (α j) (α (cycNext hn j)) := by
  unfold mpsAmplitude mpsProd
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [foldl_mul_apply (fun j => A j (s j))]
  rw [Finset.sum_comm]
  have hcollapse : ∀ β : Fin (n + 1) → Fin D,
      (∑ a : Fin D, if β 0 = a ∧ β (Fin.last n) = a then
        ∏ j : Fin n, A j (s j) (β j.castSucc) (β j.succ) else 0) =
      if β (Fin.last n) = β 0 then ∏ j : Fin n, A j (s j) (β j.castSucc) (β j.succ) else 0 := by
    intro β
    rw [Finset.sum_eq_single (β 0)]
    · simp only [true_and]
    · intro a _ ha; simp [Ne.symm ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hcollapse]
  rw [← Equiv.sum_comp (snocEquiv n (Fin D)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  change (∑ b : Fin D,
    if snocFun α b (Fin.last n) = snocFun α b 0 then
      ∏ j : Fin n, A j (s j) (snocFun α b j.castSucc) (snocFun α b j.succ)
    else 0) = _
  rw [Finset.sum_eq_single (α ⟨0, hn⟩)]
  · have h0 : snocFun α (α ⟨0, hn⟩) (0 : Fin (n + 1)) = α ⟨0, hn⟩ := by
      have hEq : (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
      rw [hEq]; exact snocFun_castSucc α _ _
    rw [snocFun_last, h0]; simp only [↓reduceIte]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [snocFun_castSucc]
    congr 1
    by_cases hjn : j.val + 1 < n
    · have h1 : j.succ = (cycNext hn j).castSucc := by
        apply Fin.ext; simp [cycNext, Nat.mod_eq_of_lt hjn]
      rw [h1, snocFun_castSucc]
    · have hjeq : j.val + 1 = n := by omega
      have h1 : j.succ = Fin.last n := Fin.ext hjeq
      have h2 : cycNext hn j = ⟨0, hn⟩ := by apply Fin.ext; simp [cycNext, hjeq]
      rw [h1, h2, snocFun_last]
  · intro b _ hb
    have h0 : snocFun α b (0 : Fin (n + 1)) = α ⟨0, hn⟩ := by
      have hEq : (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
      rw [hEq]; exact snocFun_castSucc α _ _
    rw [snocFun_last, h0]; simp [hb]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Update two distinct sites `(j, j')` of a configuration `s : Fin n → Fin d`. -/
def updTwoSites {n d : ℕ} (s : Fin n → Fin d) (j j' : Fin n) (x y : Fin d) : Fin n → Fin d :=
  fun k => if k = j then x else if k = j' then y else s k

/-- **Frustration-freeness of the MPS parent Hamiltonian (`Eqs. 3–4`, pp. 2–3)**:
For any periodic MPS `|Ψ⟩ = mpsAmplitude A` on `n ≥ 2` sites with bond dimension `D ≥ 1`, every
two-site slice `(x, y) ↦ ⟨updTwoSites s j (j+1 mod n) x y | Ψ⟩` lies in `Set.range (twoSiteMap (A j) (A (j+1)))`.
Consequently, every local projector `h_j` onto `(range Γ_j)⊥` annihilates `|Ψ⟩` (`H |Ψ⟩ = 0`). -/
theorem mps_frustration_free {n d D : ℕ} (hn : 2 ≤ n) (hD : 0 < D)
    (A : Fin n → Fin d → Matrix (Fin D) (Fin D) ℂ) (s : Fin n → Fin d) (j : Fin n) :
    let hn0 : 0 < n := by omega
    let j' := cycNext hn0 j
    ∃ X : Matrix (Fin D) (Fin D) ℂ,
      ∀ x y : Fin d, mpsAmplitude A (updTwoSites s j j' x y) = twoSiteMap (A j) (A j') X (x, y) := by
  intro hn0 j'
  have hjj' : j ≠ j' := by
    intro hEq
    have hv := congrArg Fin.val hEq
    dsimp only [j', cycNext] at hv
    by_cases hlt : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hj1 : j.val + 1 = n := by omega
      rw [hj1, Nat.mod_self] at hv; omega
  let j'' := cycNext hn0 j'
  let rest : Finset (Fin n) := (Finset.univ.erase j).erase j'
  let d0 : Fin D := ⟨0, hD⟩
  let X : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun u v =>
    ∑ α : Fin n → Fin D,
      if α j'' = u ∧ α j = v ∧ α j' = d0 then
        ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
      else 0
  refine ⟨X, fun x y => ?_⟩
  rw [mpsAmplitude_eq_bond_sum hn0]
  have hsplit_prod : ∀ α : Fin n → Fin D,
      ∏ k : Fin n, A k (updTwoSites s j j' x y k) (α k) (α (cycNext hn0 k)) =
      A j x (α j) (α j') * A j' y (α j') (α j'') *
        ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k)) := by
    intro α
    have hmem_j' : j' ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjj'.symm, Finset.mem_univ j'⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem_j', ← mul_assoc]
    have hj_upd : updTwoSites s j j' x y j = x := by simp [updTwoSites]
    have hj'_upd : updTwoSites s j j' x y j' = y := by simp [updTwoSites, hjj'.symm]
    rw [hj_upd, hj'_upd]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj' : k ≠ j' := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [updTwoSites, hkj, hkj']
  simp_rw [hsplit_prod]
  -- Notice `∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))` does NOT depend on `α j'`:
  have hindep : ∀ (α : Fin n → Fin D) (b : Fin D),
      (∏ k ∈ rest, A k (s k) (Function.update α j' b k) (Function.update α j' b (cycNext hn0 k))) =
      ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k)) := by
    intro α b
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj' : k ≠ j' := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hnext_ne : cycNext hn0 k ≠ j' := by
      intro hEq
      apply hkj
      have hv := congrArg Fin.val hEq
      dsimp only [j', cycNext] at hv
      have hk_lt := k.isLt; have hj_lt := j.isLt
      apply Fin.ext
      by_cases h1 : k.val + 1 < n <;> by_cases h2 : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_of_lt h1, show j.val + 1 = n by omega, Nat.mod_self] at hv; omega
      · rw [show k.val + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · omega
    simp [Function.update_of_ne hkj', Function.update_of_ne hnext_ne]
  -- Expand RHS `twoSiteMap (A j) (A j') X (x, y)`:
  unfold twoSiteMap
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X, Matrix.of_apply]
  -- Rewrite RHS sum over `u, v, b` as a sum over `α`:
  have hrhs_eq :
      (∑ u : Fin D, ∑ w : Fin D,
        (∑ v : Fin D,
          (∑ α : Fin n → Fin D,
            if α j'' = u ∧ α j = v ∧ α j' = d0 then
              ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
            else 0) * A j x v w) * A j' y w u) =
      ∑ α : Fin n → Fin D,
        A j x (α j) (α j') * A j' y (α j') (α j'') *
          ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k)) := by
    -- Collapse `u` and `v` sums inside the `α` sum:
    have hstep1 :
        (∑ u : Fin D, ∑ w : Fin D,
          (∑ v : Fin D,
            (∑ α : Fin n → Fin D,
              if α j'' = u ∧ α j = v ∧ α j' = d0 then
                ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
              else 0) * A j x v w) * A j' y w u) =
        ∑ w : Fin D, ∑ α : Fin n → Fin D,
          if α j' = d0 then
            A j x (α j) w * A j' y w (α j'') * ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      -- Swap `v` and `α` inside `u`:
      have hswap : ∀ u : Fin D,
          (∑ v : Fin D, ∑ α : Fin n → Fin D,
            (if α j'' = u ∧ α j = v ∧ α j' = d0 then
              ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
            else 0) * A j x v w * A j' y w u) =
          ∑ α : Fin n → Fin D,
            if α j'' = u ∧ α j' = d0 then
              A j x (α j) w * A j' y w u * ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
            else 0 := by
        intro u
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_eq_single (α j)]
        · by_cases h : α j'' = u ∧ α j' = d0
          · simp only [h.1, h.2, and_self, ↓reduceIte]; ring
          · simp [h]
        · intro v _ hv
          have h' : ¬ (α j'' = u ∧ α j = v ∧ α j' = d0) := fun hc => hv hc.2.1.symm
          simp [h']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hnorm : (∑ u : Fin D, ∑ v : Fin D, ∑ α : Fin n → Fin D,
          (if α j'' = u ∧ α j = v ∧ α j' = d0 then
            ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
          else 0) * A j x v w * A j' y w u) =
        ∑ u : Fin D, ∑ α : Fin n → Fin D,
          if α j'' = u ∧ α j' = d0 then
            A j x (α j) w * A j' y w u * ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
          else 0 := Finset.sum_congr rfl fun u _ => hswap u
      rw [Finset.sum_comm]
      calc (∑ u : Fin D, ∑ v : Fin D, ∑ α : Fin n → Fin D,
            (if α j'' = u ∧ α j = v ∧ α j' = d0 then
              ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
            else 0) * A j x v w * A j' y w u)
          = ∑ u : Fin D, ∑ α : Fin n → Fin D,
              if α j'' = u ∧ α j' = d0 then
                A j x (α j) w * A j' y w u * ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
              else 0 := hnorm
        _ = ∑ α : Fin n → Fin D, ∑ u : Fin D,
              if α j'' = u ∧ α j' = d0 then
                A j x (α j) w * A j' y w u * ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
              else 0 := Finset.sum_comm
        _ = ∑ α : Fin n → Fin D,
              if α j' = d0 then
                A j x (α j) w * A j' y w (α j'') * ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
              else 0 := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_eq_single (α j'')]
            · simp
            · intro u _ hu; simp [Ne.symm hu]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hstep1]
    -- Reindex `∑ w, ∑ α with α j' = d0` to `∑ α` via `α ↦ (α j', Function.update α j' d0)`:
    have hbij : (∑ w : Fin D, ∑ α : Fin n → Fin D,
        if α j' = d0 then
          A j x (α j) w * A j' y w (α j'') * ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k))
        else 0) =
      ∑ α : Fin n → Fin D,
        A j x (α j) (α j') * A j' y (α j') (α j'') *
          ∏ k ∈ rest, A k (s k) (α k) (α (cycNext hn0 k)) := by
      let fprod : Fin D × (Fin n → Fin D) → ℂ := fun p =>
        if p.2 j' = d0 then
          A j x (p.2 j) p.1 * A j' y p.1 (p.2 j'') * ∏ k ∈ rest, A k (s k) (p.2 k) (p.2 (cycNext hn0 k))
        else 0
      have hprod_sum : (∑ w : Fin D, ∑ α : Fin n → Fin D, fprod (w, α)) =
          ∑ p : Fin D × (Fin n → Fin D), fprod p := (Fintype.sum_prod_type fprod).symm
      change (∑ w : Fin D, ∑ α : Fin n → Fin D, fprod (w, α)) = _
      rw [hprod_sum]
      dsimp only [fprod]
      rw [← Finset.sum_filter (p := fun p : Fin D × (Fin n → Fin D) => p.2 j' = d0)]
      refine Finset.sum_bij (fun p _ => Function.update p.2 j' p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h1 : p₁.2 j' = d0 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.2 j' = d0 := (Finset.mem_filter.mp hp₂).2
        have hw : p₁.1 = p₂.1 := by
          have h := congrFun hEq j'; simpa using h
        have hα : p₁.2 = p₂.2 := funext fun k => by
          by_cases hk : k = j'
          · subst hk; rw [h1, h2]
          · have h := congrFun hEq k; simpa [Function.update_of_ne hk] using h
        exact Prod.ext hw hα
      · intro α _
        refine ⟨(α j', Function.update α j' d0), ?_, ?_⟩
        · simp [Finset.mem_filter]
        · funext k
          by_cases hk : k = j'
          · subst hk; simp
          · simp [Function.update_of_ne hk]
      · intro p _
        have hj''_ne : j'' ≠ j' := by
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp only [j'', cycNext] at hv
          by_cases hlt : j'.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have h1 : j'.val + 1 = n := by omega
            rw [h1, Nat.mod_self] at hv; omega
        simp only [Function.update_self, Function.update_of_ne hjj', Function.update_of_ne hj''_ne,
          hindep p.2 p.1]
    exact hbij
  exact hrhs_eq.symm

/-- **Injective MPS Parent-Hamiltonian Ground-State Uniqueness (p. 3 of arXiv:1002.3839v2,
following [2, 10])**:
Suppose `n ≥ 2`, `D ≥ 1`, and each site tensor `A j : Fin d → Matrix (Fin D) (Fin D) ℂ` is
**injective** (`span {A_j^s}_s = M_D(ℂ)`, i.e., every elementary matrix unit `E_{a,b}` is a linear
combination of `{A_j^s}`). Then any global state vector `Φ : (Fin n → Fin d) → ℂ` annihilated by
every local parent-Hamiltonian projector (i.e., whose two-site slice on every periodic adjacent
pair `(j, (j+1) mod n)` lies in `Set.range (twoSiteMap (A j) (A (j+1)))`) is a scalar multiple of
the periodic MPS `|Ψ⟩ = mpsAmplitude A`:
`∃ α : ℂ, Φ = α • mpsAmplitude A`. -/
theorem injective_mps_unique_ground_state {n d D : ℕ} (hn : 2 ≤ n) (hD : 0 < D)
    (A : Fin n → Fin d → Matrix (Fin D) (Fin D) ℂ)
    (hInj : ∀ (j : Fin n) (a b : Fin D), ∃ c : Fin d → ℂ,
      ∑ s : Fin d, c s • A j s = Matrix.single a b 1)
    (Φ : (Fin n → Fin d) → ℂ)
    (hGround : ∀ (j : Fin n) (s : Fin n → Fin d),
      let hn0 : 0 < n := by omega
      let j' := cycNext hn0 j
      ∃ X : Matrix (Fin D) (Fin D) ℂ,
        ∀ x y : Fin d, Φ (updTwoSites s j j' x y) = twoSiteMap (A j) (A j') X (x, y)) :
    ∃ α : ℂ, Φ = α • mpsAmplitude A := by
  have hn0 : 0 < n := by omega
  -- Choose dual coefficients `c j a b : Fin d → ℂ` with `∑ s, c j a b s • A j s = E_{a,b}`:
  choose c hc using hInj
  have hd0 : 0 < d := by
    by_contra h0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have h1 := hc ⟨0, hn0⟩ ⟨0, hD⟩ ⟨0, hD⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
    have h2 := congrFun (congrFun h1 ⟨0, hD⟩) ⟨0, hD⟩
    simp [Matrix.single] at h2
  let s0 : Fin d := ⟨0, hd0⟩
  -- Helper: contracting `Tr(M * A j s)` with `c j a b s` extracts `M b a`:
  have hcontract1 : ∀ (j : Fin n) (a b : Fin D) (M : Matrix (Fin D) (Fin D) ℂ),
      ∑ s : Fin d, c j a b s * (M * A j s).trace = M b a := by
    intro j a b M
    have hlin : (∑ s : Fin d, c j a b s * (M * A j s).trace) =
        (M * ∑ s : Fin d, c j a b s • A j s).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hlin, hc j a b]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [hka.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro r _ hrb
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Ne.symm hrb]
    · intro h; exact absurd (Finset.mem_univ b) h
  -- Helper: single-site reconstruction for any `f s = (M * A j s).trace`:
  have hrecon1 : ∀ (j : Fin n) (M : Matrix (Fin D) (Fin D) ℂ) (x : Fin d),
      ∑ p : Fin D × Fin D, A j x p.1 p.2 * (∑ s : Fin d, c j p.1 p.2 s * (M * A j s).trace) =
      (M * A j x).trace := by
    intro j M x
    simp_rw [hcontract1 j _ _ M]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  -- Helper: two-site contraction `∑ x y, c j a b x * c j' u v y * Tr(X A_j^x A_{j'}^y)`:
  have hcontract2 : ∀ (j j' : Fin n) (a b u v : Fin D) (X : Matrix (Fin D) (Fin D) ℂ),
      ∑ x : Fin d, ∑ y : Fin d, c j a b x * c j' u v y * twoSiteMap (A j) (A j') X (x, y) =
      if b = u then X v a else 0 := by
    intro j j' a b u v X
    unfold twoSiteMap
    have hstep1 : ∀ x : Fin d,
        ∑ y : Fin d, c j a b x * c j' u v y * (X * A j x * A j' y).trace =
        c j a b x * (X * A j x) v u := by
      intro x
      have hf : ∀ y : Fin d, c j a b x * c j' u v y * (X * A j x * A j' y).trace =
          c j a b x * (c j' u v y * (X * A j x * A j' y).trace) := fun y => by ring
      simp_rw [hf, ← Finset.mul_sum, hcontract1 j' u v (X * A j x)]
    simp_rw [hstep1]
    have hstep2 : ∑ x : Fin d, c j a b x * (X * A j x) v u =
        (X * ∑ x : Fin d, c j a b x • A j x) v u := by
      rw [Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [hstep2, hc j a b, Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.single]
      by_cases hbu : b = u
      · subst hbu; simp
      · simp [hbu]
    · intro k _ hka; simp [Matrix.single, hka.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  -- Define the fully contracted tensor `T : (Fin n → Fin D × Fin D) → ℂ`:
  let T : (Fin n → Fin D × Fin D) → ℂ := fun p =>
    ∑ s : Fin n → Fin d, (∏ k : Fin n, c k (p k).1 (p k).2 (s k)) * Φ s
  -- Step 1: Full `n`-site reconstruction `Φ s = ∑ p, (∏ k, A k (s k) (p k).1 (p k).2) * T p`:
  have hrecon_full : ∀ s : Fin n → Fin d,
      Φ s = ∑ p : Fin n → Fin D × Fin D, (∏ k : Fin n, A k (s k) (p k).1 (p k).2) * T p := by
    -- Inductively expand sites `k < r` (`0 ≤ r ≤ n`):
    have hstep : ∀ (r : ℕ) (hr : r ≤ n) (s : Fin n → Fin d),
        Φ s = ∑ p : Fin r → Fin D × Fin D, ∑ t : Fin r → Fin d,
          (∏ k : Fin r, A ⟨k.val, by omega⟩ (s ⟨k.val, by omega⟩) (p k).1 (p k).2 *
            c ⟨k.val, by omega⟩ (p k).1 (p k).2 (t k)) *
          Φ (fun j : Fin n => if hj : j.val < r then t ⟨j.val, hj⟩ else s j) := by
      intro r
      induction r with
      | zero =>
        intro _ s
        rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
        · rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
          · simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
            congr 1
          · intro t _ ht; exfalso; exact ht (funext fun i => Fin.elim0 i)
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hp; exfalso; exact hp (funext fun i => Fin.elim0 i)
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ r ih =>
        intro hr s
        rw [ih (by omega) s]
        let jr : Fin n := ⟨r, by omega⟩
        let jr' : Fin n := cycNext hn0 jr
        have hjj' : jr ≠ jr' := by
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp only [jr, jr', cycNext] at hv
          by_cases hlt : r + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have h1 : r + 1 = n := by omega
            rw [h1, Nat.mod_self] at hv; omega
        -- Expand `Φ` at site `jr` inside each `(p, t)` term using `hGround jr` + `hrecon1 jr`:
        have hsite : ∀ (t : Fin r → Fin d),
            let s' : Fin n → Fin d := fun j : Fin n => if hj : j.val < r then t ⟨j.val, hj⟩ else s j
            Φ s' = ∑ q : Fin D × Fin D, ∑ x : Fin d,
              (A jr (s jr) q.1 q.2 * c jr q.1 q.2 x) *
              Φ (Function.update s' jr x) := by
          intro t s'
          obtain ⟨X, hX⟩ := hGround jr s'
          let M : Matrix (Fin D) (Fin D) ℂ := A jr' (s' jr') * X
          have hslice : ∀ x : Fin d, Φ (Function.update s' jr x) = (M * A jr x).trace := by
            intro x
            have hupd : Function.update s' jr x = updTwoSites s' jr jr' x (s' jr') := by
              funext k
              by_cases h1 : k = jr
              · subst h1; simp [updTwoSites]
              · by_cases h2 : k = jr'
                · subst h2; simp [updTwoSites, h1]
                · simp [updTwoSites, h1, h2]
            rw [hupd, hX x (s' jr')]
            unfold twoSiteMap; dsimp only [M]
            rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
          have hs'_jr : s' jr = s jr := by simp [s', jr]
          have h0 : Φ s' = (M * A jr (s jr)).trace := by
            have h1 : Function.update s' jr (s jr) = s' := by
              funext k; by_cases hk : k = jr
              · subst hk; simp [hs'_jr]
              · simp [Function.update_of_ne hk]
            rw [← h1, hslice (s jr)]
          rw [h0, ← hrecon1 jr M (s jr)]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hslice x]; ring
        simp_rw [hsite]
        -- Reindex `((p : Fin r → _), (q : Fin D × Fin D))` to `Fin (r + 1) → _` via `Fin.snoc`, and similarly `(t, x)`:
        rw [← Equiv.sum_comp (snocEquiv r (Fin D × Fin D)), Fintype.sum_prod_type]
        conv_rhs => arg 2; ext p; arg 2; ext q; rw [← Equiv.sum_comp (snocEquiv r (Fin d)), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        -- Push outer scalar into inner sum and swap `t` and `q`:
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun x _ => ?_
        change _ = (∏ k : Fin (r + 1),
            A ⟨k.val, by omega⟩ (s ⟨k.val, by omega⟩) (snocFun p q k).1 (snocFun p q k).2 *
            c ⟨k.val, by omega⟩ (snocFun p q k).1 (snocFun p q k).2 (snocFun t x k)) *
          Φ (fun j : Fin n => if hj : j.val < r + 1 then snocFun t x ⟨j.val, hj⟩ else s j)
        rw [Fin.prod_univ_castSucc]
        have hprod_eq : (∏ k : Fin r,
            A ⟨k.castSucc.val, by omega⟩ (s ⟨k.castSucc.val, by omega⟩) (snocFun p q k.castSucc).1
              (snocFun p q k.castSucc).2 *
            c ⟨k.castSucc.val, by omega⟩ (snocFun p q k.castSucc).1 (snocFun p q k.castSucc).2
              (snocFun t x k.castSucc)) =
          ∏ k : Fin r,
            A ⟨k.val, by omega⟩ (s ⟨k.val, by omega⟩) (p k).1 (p k).2 *
            c ⟨k.val, by omega⟩ (p k).1 (p k).2 (t k) := by
          refine Finset.prod_congr rfl fun k _ => by
            rw [snocFun_castSucc, snocFun_castSucc]; rfl
        have hlast_eq :
            A ⟨(Fin.last r).val, by omega⟩ (s ⟨(Fin.last r).val, by omega⟩) (snocFun p q (Fin.last r)).1
              (snocFun p q (Fin.last r)).2 *
            c ⟨(Fin.last r).val, by omega⟩ (snocFun p q (Fin.last r)).1 (snocFun p q (Fin.last r)).2
              (snocFun t x (Fin.last r)) =
            A jr (s jr) q.1 q.2 * c jr q.1 q.2 x := by
          rw [snocFun_last, snocFun_last]; rfl
        have hfn_eq : Function.update (fun j : Fin n => if hj : j.val < r then t ⟨j.val, hj⟩ else s j) jr x =
            fun j : Fin n => if hj : j.val < r + 1 then snocFun t x ⟨j.val, hj⟩ else s j := by
          funext j
          by_cases hjr : j.val < r
          · have hne : j ≠ jr := fun h => by have := congrArg Fin.val h; dsimp only [jr] at this; omega
            have hjr1 : j.val < r + 1 := by omega
            have hcast : (⟨j.val, hjr1⟩ : Fin (r + 1)) = (⟨j.val, hjr⟩ : Fin r).castSucc := rfl
            simp only [Function.update_of_ne hne, hjr, hjr1, ↓reduceDIte, hcast, snocFun_castSucc]
          · by_cases hjeq : j = jr
            · subst hjeq
              have hjr1 : jr.val < r + 1 := by dsimp only [jr]; omega
              have hlast : (⟨jr.val, hjr1⟩ : Fin (r + 1)) = Fin.last r := Fin.ext rfl
              simp only [Function.update_self, hjr1, ↓reduceDIte, hlast, snocFun_last]
            · have hjr1 : ¬ j.val < r + 1 := by
                have hne : j.val ≠ r := fun h => hjeq (Fin.ext h)
                omega
              simp only [Function.update_of_ne hjeq, hjr, hjr1, ↓reduceDIte]
        rw [hprod_eq, hlast_eq, hfn_eq]
        ring
    intro s
    have hfull := hstep n (le_refl n) s
    rw [hfull]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfn : (fun j : Fin n => if hj : j.val < n then t ⟨j.val, hj⟩ else s j) = t :=
      funext fun j => by simp [j.isLt]
    rw [hfn, Finset.prod_mul_distrib]
    ring
  -- Step 2: Adjacent bond constraint on `T p`:
  -- If `(p j).2 ≠ (p j').1` then `T p = 0`, and if `(p j).2 = (p j').1` then `T` is independent of that bond!
  have hbond : ∀ (j : Fin n) (p : Fin n → Fin D × Fin D),
      let j' := cycNext hn0 j
      ((p j).2 ≠ (p j').1 → T p = 0) ∧
      ((p j).2 = (p j').1 → ∀ b : Fin D,
        T (Function.update (Function.update p j ((p j).1, b)) j' (b, (p j').2)) = T p) := by
    intro j p j'
    have hjj' : j ≠ j' := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp only [j', cycNext] at hv
      by_cases hlt : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have h1 : j.val + 1 = n := by omega
        rw [h1, Nat.mod_self] at hv; omega
    -- Rewrite `T q` by splitting `s` into `(s j, s j', s_rest)` where `s_rest : {k // k ≠ j ∧ k ≠ j'} → Fin d`:
    let Srest := {k : Fin n // k ≠ j ∧ k ≠ j'}
    let eS : (Fin d × Fin d) × (Srest → Fin d) ≃ (Fin n → Fin d) :=
      { toFun := fun pair k =>
          if hk1 : k = j then pair.1.1
          else if hk2 : k = j' then pair.1.2
          else pair.2 ⟨k, hk1, hk2⟩
        invFun := fun s => ((s j, s j'), fun k => s k.1)
        left_inv := fun ⟨⟨x, y⟩, r⟩ => Prod.ext
          (Prod.ext (by simp) (by simp [hjj'.symm]))
          (funext fun ⟨k, hk1, hk2⟩ => by simp [hk1, hk2])
        right_inv := fun s => funext fun k => by
          by_cases hk1 : k = j
          · subst hk1; simp
          · by_cases hk2 : k = j'
            · subst hk2; simp [hk1]
            · simp [hk1, hk2] }
    have hT_eval : ∀ (q : Fin n → Fin D × Fin D),
        T q = ∑ r : Srest → Fin d,
          (∏ k ∈ (Finset.univ.erase j).erase j',
            c k (q k).1 (q k).2 (eS ((s0, s0), r) k)) *
          (∑ x : Fin d, ∑ y : Fin d,
            c j (q j).1 (q j).2 x * c j' (q j').1 (q j').2 y *
            Φ (updTwoSites (eS ((s0, s0), r)) j j' x y)) := by
      intro q
      dsimp only [T]
      rw [← Equiv.sum_comp eS, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hmem_j' : j' ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjj'.symm, Finset.mem_univ j'⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem_j']
      have he_j : eS ((x, y), r) j = x := by simp [eS]
      have he_j' : eS ((x, y), r) j' = y := by simp [eS, hjj'.symm]
      have hupd : eS ((x, y), r) = updTwoSites (eS ((s0, s0), r)) j j' x y := by
        funext k
        by_cases hk1 : k = j
        · subst hk1; simp [eS, updTwoSites]
        · by_cases hk2 : k = j'
          · subst hk2; simp [eS, updTwoSites, hk1]
          · simp [eS, updTwoSites, hk1, hk2]
      have hprod_rest : (∏ k ∈ (Finset.univ.erase j).erase j', c k (q k).1 (q k).2 (eS ((x, y), r) k)) =
          ∏ k ∈ (Finset.univ.erase j).erase j', c k (q k).1 (q k).2 (eS ((s0, s0), r) k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj' : k ≠ j' := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [eS, hkj, hkj']
      rw [he_j, he_j', hprod_rest, hupd]; ring
    have hinner : ∀ (q : Fin n → Fin D × Fin D) (r : Srest → Fin d),
        ∃ X : Matrix (Fin D) (Fin D) ℂ,
          (∑ x : Fin d, ∑ y : Fin d,
            c j (q j).1 (q j).2 x * c j' (q j').1 (q j').2 y *
            Φ (updTwoSites (eS ((s0, s0), r)) j j' x y)) =
          if (q j).2 = (q j').1 then X (q j').2 (q j).1 else 0 := by
      intro q r
      obtain ⟨X, hX⟩ := hGround j (eS ((s0, s0), r))
      refine ⟨X, ?_⟩
      dsimp only [j']
      simp_rw [hX]
      exact hcontract2 j (cycNext hn0 j) (q j).1 (q j).2 (q (cycNext hn0 j)).1 (q (cycNext hn0 j)).2 X
    -- Part 1: `(p j).2 ≠ (p j').1 → T p = 0`:
    constructor
    · intro hne
      rw [hT_eval p]
      refine Finset.sum_eq_zero fun r _ => ?_
      obtain ⟨X, hX⟩ := hinner p r
      rw [hX]; simp [hne]
    -- Part 2: `(p j).2 = (p j').1 → T (updated) = T p`:
    · intro heq b
      let q : Fin n → Fin D × Fin D :=
        Function.update (Function.update p j ((p j).1, b)) j' (b, (p j').2)
      rw [hT_eval q, hT_eval p]
      refine Finset.sum_congr rfl fun r _ => ?_
      obtain ⟨X, hX⟩ := hGround j (eS ((s0, s0), r))
      have hrest_eq : (∏ k ∈ (Finset.univ.erase j).erase j', c k (q k).1 (q k).2 (eS ((s0, s0), r) k)) =
          ∏ k ∈ (Finset.univ.erase j).erase j', c k (p k).1 (p k).2 (eS ((s0, s0), r) k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj' : k ≠ j' := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [q, Function.update_of_ne hkj', Function.update_of_ne hkj]
      rw [hrest_eq]
      congr 1
      have hqj : q j = ((p j).1, b) := by simp [q, Function.update_of_ne hjj']
      have hqj' : q j' = (b, (p j').2) := by simp [q]
      dsimp only [j'] at heq hqj hqj' ⊢
      simp_rw [hX]
      rw [hcontract2 j (cycNext hn0 j) (q j).1 (q j).2 (q (cycNext hn0 j)).1 (q (cycNext hn0 j)).2 X,
        hcontract2 j (cycNext hn0 j) (p j).1 (p j).2 (p (cycNext hn0 j)).1 (p (cycNext hn0 j)).2 X,
        hqj, hqj']
      simp [heq]
  -- Step 3: Collapse all bond-matched configurations `p` to the constant `p₀ = fun _ => (d₀, d₀)`:
  let d0 : Fin D := ⟨0, hD⟩
  let p0 : Fin n → Fin D × Fin D := fun _ => (d0, d0)
  have hT_collapse : ∀ p : Fin n → Fin D × Fin D,
      T p = if (∀ j : Fin n, (p j).2 = (p (cycNext hn0 j)).1) then T p0 else 0 := by
    intro p
    by_cases hmatch : ∀ j : Fin n, (p j).2 = (p (cycNext hn0 j)).1
    · rw [show (if ∀ j : Fin n, (p j).2 = (p (cycNext hn0 j)).1 then T p0 else 0) = T p0 from
        ite_eq_left_iff.mpr fun h => absurd hmatch h]
      -- Inductively zero out bonds `0, 1, ..., k-1` (for `0 ≤ k ≤ n`):
      let stepP : ℕ → (Fin n → Fin D × Fin D) := fun k j =>
        (if (j.val + n - 1) % n < k then d0 else (p j).1,
         if j.val < k then d0 else (p j).2)
      have hstep_match : ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n),
          (stepP k j).2 = (stepP k (cycNext hn0 j)).1 := by
        intro k hk j
        dsimp only [stepP, cycNext]
        have hprev : ((j.val + 1) % n + n - 1) % n = j.val := by
          have hj := j.isLt
          by_cases hlt : j.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt, show j.val + 1 + n - 1 = j.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have h1 : j.val + 1 = n := by omega
            rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hprev]
        split_ifs with hlt
        · rfl
        · exact hmatch j
      have hstep_eq : ∀ (k : ℕ) (hk : k ≤ n), T (stepP k) = T p := by
        intro k
        induction k with
        | zero =>
          intro _
          have h0 : stepP 0 = p := funext fun j => by simp [stepP]
          rw [h0]
        | succ k ih =>
          intro hk
          let jk : Fin n := ⟨k, by omega⟩
          let jk' : Fin n := cycNext hn0 jk
          have hupd : stepP (k + 1) =
              Function.update (Function.update (stepP k) jk ((stepP k jk).1, d0)) jk' (d0, (stepP k jk').2) := by
            funext j
            have hjj' : jk ≠ jk' := by
              intro hEq
              have hv := congrArg Fin.val hEq
              dsimp only [jk, jk', cycNext] at hv
              by_cases hlt : k + 1 < n
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · have h1 : k + 1 = n := by omega
                rw [h1, Nat.mod_self] at hv; omega
            have hprev_eq : (j.val + n - 1) % n = k ↔ j = jk' := by
              have hj := j.isLt
              constructor
              · intro h
                apply Fin.ext; dsimp only [jk', jk, cycNext]
                by_cases hlt : k + 1 < n
                · rw [Nat.mod_eq_of_lt hlt]
                  by_cases hj0 : j.val = 0
                  · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
                  · rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)] at h; omega
                · have h1 : k + 1 = n := by omega
                  rw [h1, Nat.mod_self]
                  by_cases hj0 : j.val = 0
                  · exact hj0
                  · rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)] at h; omega
              · intro h; subst h; dsimp only [jk', jk, cycNext]
                by_cases hlt : k + 1 < n
                · rw [Nat.mod_eq_of_lt hlt, show k + 1 + n - 1 = k + n by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · have h1 : k + 1 = n := by omega
                  rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            by_cases h1 : j = jk'
            · subst h1
              rw [Function.update_self]
              have hp_eq : (jk'.val + n - 1) % n = k := hprev_eq.mpr rfl
              have hlt1 : (jk'.val + n - 1) % n < k + 1 := by omega
              have hjk'_ne_jk : jk'.val ≠ k := fun h => hjj' (Fin.ext h.symm)
              have hlt2 : (jk'.val < k + 1) ↔ (jk'.val < k) := by omega
              dsimp only [stepP]
              apply Prod.ext
              · simp [hlt1]
              · simp [hlt2]
            · rw [Function.update_of_ne h1]
              have hp_ne : (j.val + n - 1) % n ≠ k := fun h => h1 (hprev_eq.mp h)
              have hlt1 : ((j.val + n - 1) % n < k + 1) ↔ ((j.val + n - 1) % n < k) := by omega
              by_cases h2 : j = jk
              · subst h2
                rw [Function.update_self]
                dsimp only [stepP]
                apply Prod.ext
                · simp [hlt1]
                · simp [jk]
              · rw [Function.update_of_ne h2]
                have hne : j.val ≠ k := fun h => h2 (Fin.ext h)
                have hlt2 : (j.val < k + 1) ↔ (j.val < k) := by omega
                dsimp only [stepP]
                apply Prod.ext
                · simp [hlt1]
                · simp [hlt2]
          rw [hupd, (hbond jk (stepP k)).2 (hstep_match k (by omega) jk) d0, ih (by omega)]
      have hstep_n : stepP n = p0 := by
        funext j
        have h1 : (j.val + n - 1) % n < n := Nat.mod_lt _ hn0
        have h2 : j.val < n := j.isLt
        simp [stepP, p0, h1, h2]
      rw [← hstep_n, hstep_eq n (le_refl n)]
    · simp only [hmatch, ↓reduceIte]
      push Not at hmatch
      obtain ⟨j, hj⟩ := hmatch
      exact (hbond j p).1 hj
  -- Step 4: Plug `hT_collapse` into `hrecon_full` and recognize `mpsAmplitude A`:
  refine ⟨T p0, funext fun s => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hrecon_full s, mpsAmplitude_eq_bond_sum hn0]
  conv_lhs => arg 2; ext p; rw [hT_collapse p]
  rw [Finset.mul_sum]
  have hmul_ite : ∀ p : Fin n → Fin D × Fin D,
      (∏ k : Fin n, A k (s k) (p k).1 (p k).2) *
        (if ∀ j : Fin n, (p j).2 = (p (cycNext hn0 j)).1 then T p0 else 0) =
      if ∀ j : Fin n, (p j).2 = (p (cycNext hn0 j)).1 then
        (∏ k : Fin n, A k (s k) (p k).1 (p k).2) * T p0
      else 0 := fun p => by split_ifs <;> simp
  simp_rw [hmul_ite]
  rw [← Finset.sum_filter (p := fun p : Fin n → Fin D × Fin D =>
    ∀ j : Fin n, (p j).2 = (p (cycNext hn0 j)).1)]
  -- Bijection between bond-matched `p` and `α : Fin n → Fin D`:
  refine Finset.sum_bij (fun p _ j => (p j).1) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hm1 := (Finset.mem_filter.mp hp₁).2
    have hm2 := (Finset.mem_filter.mp hp₂).2
    funext j
    apply Prod.ext
    · exact congrFun hEq j
    · rw [hm1 j, hm2 j]; exact congrFun hEq (cycNext hn0 j)
  · intro α _
    refine ⟨fun j => (α j, α (cycNext hn0 j)), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  · intro p hp
    have hm := (Finset.mem_filter.mp hp).2
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by rw [hm j]

/-! ## Section 5: GHZ Degeneracy & Finitely Correlated Operator Space (Eq. 7, p. 4) -/

/-- `n`-qubit GHZ-type state `|GHZ_φ⟩ = (1/√2)(|0…0⟩ + e^{iφ} |1…1⟩)` (p. 4, "Degeneracy and
singular cases"). -/
noncomputable def ghzVec (n : ℕ) (φ : ℝ) : (Fin n → Fin 2) → ℂ := fun s =>
  if s = (fun _ => 0) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  else if s = (fun _ => 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  else 0

/-- **GHZ Degeneracy & String Witness (p. 4 of arXiv:1002.3839v2)**:
For `n ≥ 2` and any phase `φ : ℝ`:
1. `|GHZ_φ⟩` is normalized (`∑_s ‖GHZ_φ(s)‖² = 1`);
2. For any proper subset `S : Finset (Fin n)` (`∃ k₀, k₀ ∉ S`), the reduced density matrix entry
   `ρ_S(x, y) = ∑_{z : {k // k ∉ S} → Fin 2} GHZ_φ(merge x z) · conj(GHZ_φ(merge y z))`
   is completely independent of `φ` (equals `1/2` if `x = y = 0` or `x = y = 1`, else `0`);
3. The global string operator `X^{⊗n}` distinguishes `φ`:
   `⟨GHZ_φ | X^{⊗n} | GHZ_φ⟩ = cos φ`. -/
theorem ghz_local_indistinguishable_and_string_witness {n : ℕ} (hn : 2 ≤ n) (φ : ℝ) :
    (∑ s : Fin n → Fin 2, Complex.normSq (ghzVec n φ s) = 1) ∧
    (∀ (S : Finset (Fin n)) (k₁ k₀ : Fin n), k₁ ∈ S → k₀ ∉ S →
      ∀ (x y : {k : Fin n // k ∈ S} → Fin 2),
        (∑ z : {k : Fin n // k ∉ S} → Fin 2,
          let merge : ({k : Fin n // k ∈ S} → Fin 2) → (Fin n → Fin 2) :=
            fun w k => if hk : k ∈ S then w ⟨k, hk⟩ else z ⟨k, hk⟩
          ghzVec n φ (merge x) * star (ghzVec n φ (merge y))) =
        if (x = (fun _ => 0) ∧ y = (fun _ => 0)) ∨ (x = (fun _ => 1) ∧ y = (fun _ => 1)) then
          ((2 : ℂ)⁻¹)
        else 0) ∧
    (∑ s : Fin n → Fin 2,
      star (ghzVec n φ s) * ghzVec n φ (fun k => if s k = 0 then 1 else 0)) = (Real.cos φ : ℂ) := by
  have h01 : (fun _ : Fin n => (0 : Fin 2)) ≠ (fun _ : Fin n => (1 : Fin 2)) := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    exact absurd h0 (by decide)
  have hinv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have hexp_normSq : Complex.normSq (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
    rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hexp_mul_star : Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hexp_normSq, Complex.ofReal_one]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Normalization:
    have hsplit : ∑ s : Fin n → Fin 2, Complex.normSq (ghzVec n φ s) =
        Complex.normSq (ghzVec n φ (fun _ => 0)) + Complex.normSq (ghzVec n φ (fun _ => 1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin n => (0 : Fin 2)))]
      congr 1
      rw [Finset.sum_eq_single (fun _ : Fin n => (1 : Fin 2))]
      · intro s hs hne1
        have hne0 : s ≠ (fun _ : Fin n => (0 : Fin 2)) := (Finset.mem_erase.mp hs).1
        simp [ghzVec, hne0, hne1]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)
    rw [hsplit]
    simp only [ghzVec, ↓reduceIte, h01.symm, map_mul, hexp_normSq, mul_one,
      Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · -- Part 2: Nonempty proper local reduced density matrix is independent of `φ`:
    intro S k₁ k₀ hk₁ hk₀ x y
    have h01S : (fun _ : {k : Fin n // k ∈ S} => (0 : Fin 2)) ≠ (fun _ => (1 : Fin 2)) := by
      intro h; have := congrFun h ⟨k₁, hk₁⟩; exact absurd this (by decide)
    let z0 : {k : Fin n // k ∉ S} → Fin 2 := fun _ => 0
    let z1 : {k : Fin n // k ∉ S} → Fin 2 := fun _ => 1
    have hz01 : z0 ≠ z1 := fun h => by
      have := congrFun h ⟨k₀, hk₀⟩
      exact absurd this (by decide)
    -- Only `z = z0` or `z = z1` can give a nonzero summand!
    have hsum2 : (∑ z : {k : Fin n // k ∉ S} → Fin 2,
        let merge : ({k : Fin n // k ∈ S} → Fin 2) → (Fin n → Fin 2) :=
          fun w k => if hk : k ∈ S then w ⟨k, hk⟩ else z ⟨k, hk⟩
        ghzVec n φ (merge x) * star (ghzVec n φ (merge y))) =
      (ghzVec n φ (fun k => if hk : k ∈ S then x ⟨k, hk⟩ else z0 ⟨k, hk⟩) *
        star (ghzVec n φ (fun k => if hk : k ∈ S then y ⟨k, hk⟩ else z0 ⟨k, hk⟩))) +
      (ghzVec n φ (fun k => if hk : k ∈ S then x ⟨k, hk⟩ else z1 ⟨k, hk⟩) *
        star (ghzVec n φ (fun k => if hk : k ∈ S then y ⟨k, hk⟩ else z1 ⟨k, hk⟩))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      congr 1
      rw [Finset.sum_eq_single z1]
      · intro z hz hne1
        have hne0 : z ≠ z0 := (Finset.mem_erase.mp hz).1
        have hmx0 : (fun k => if hk : k ∈ S then x ⟨k, hk⟩ else z ⟨k, hk⟩) ≠ (fun _ => 0) := by
          intro hEq; apply hne0; funext ⟨k, hk⟩
          have := congrFun hEq k; simp [hk] at this; exact this
        have hmx1 : (fun k => if hk : k ∈ S then x ⟨k, hk⟩ else z ⟨k, hk⟩) ≠ (fun _ => 1) := by
          intro hEq; apply hne1; funext ⟨k, hk⟩
          have := congrFun hEq k; simp [hk] at this; exact this
        simp [ghzVec, hmx0, hmx1]
      · intro hmem; exfalso; exact hmem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ _⟩)
    rw [hsum2]
    have hmerge0_ne1 : ∀ w : {k : Fin n // k ∈ S} → Fin 2,
        (fun k => if hk : k ∈ S then w ⟨k, hk⟩ else z0 ⟨k, hk⟩) ≠ (fun _ => 1) := by
      intro w hEq; have := congrFun hEq k₀; simp [hk₀, z0] at this
    have hmerge1_ne0 : ∀ w : {k : Fin n // k ∈ S} → Fin 2,
        (fun k => if hk : k ∈ S then w ⟨k, hk⟩ else z1 ⟨k, hk⟩) ≠ (fun _ => 0) := by
      intro w hEq; have := congrFun hEq k₀; simp [hk₀, z1] at this
    have hmerge0_iff : ∀ w : {k : Fin n // k ∈ S} → Fin 2,
        ((fun k => if hk : k ∈ S then w ⟨k, hk⟩ else z0 ⟨k, hk⟩) = (fun _ => 0)) ↔ (w = fun _ => 0) := by
      intro w; constructor
      · intro h; funext ⟨k, hk⟩; have := congrFun h k; simpa [hk] using this
      · intro h; subst h; funext k; split_ifs <;> rfl
    have hmerge1_iff : ∀ w : {k : Fin n // k ∈ S} → Fin 2,
        ((fun k => if hk : k ∈ S then w ⟨k, hk⟩ else z1 ⟨k, hk⟩) = (fun _ => 1)) ↔ (w = fun _ => 1) := by
      intro w; constructor
      · intro h; funext ⟨k, hk⟩; have := congrFun h k; simpa [hk] using this
      · intro h; subst h; funext k; split_ifs <;> rfl
    have hterm1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) = (2 : ℂ)⁻¹ := by
      rw [star_mul']
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
            (star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (Complex.exp (Complex.I * (φ : ℂ))))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ)))) := by ring
        _ = (2 : ℂ)⁻¹ := by rw [hinv_sq, hexp_mul_star, mul_one]
    simp only [ghzVec, hmerge0_ne1, hmerge1_ne0, hmerge0_iff, hmerge1_iff, ↓reduceIte]
    by_cases hx0 : x = (fun _ => 0) <;> by_cases hy0 : y = (fun _ => 0) <;>
    by_cases hx1 : x = (fun _ => 1) <;> by_cases hy1 : y = (fun _ => 1)
    all_goals
      try (exfalso; exact h01S (hx0.symm.trans hx1))
      try (exfalso; exact h01S (hy0.symm.trans hy1))
    all_goals
      simp only [hx0, hy0, hx1, hy1, h01S, h01S.symm, ↓reduceIte, and_self, and_false, false_and,
        or_self, true_or, or_true, zero_mul, mul_zero, star_zero, add_zero, zero_add]
    all_goals
      try exact hinv_sq
      try exact hterm1
  · -- Part 3: `⟨GHZ_φ | X^{⊗n} | GHZ_φ⟩ = cos φ`:
    have hsplit : (∑ s : Fin n → Fin 2,
        star (ghzVec n φ s) * ghzVec n φ (fun k => if s k = 0 then 1 else 0)) =
      (star (ghzVec n φ (fun _ => 0)) * ghzVec n φ (fun _ => 1)) +
      (star (ghzVec n φ (fun _ => 1)) * ghzVec n φ (fun _ => 0)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin n => (0 : Fin 2)))]
      have h0flip : (fun k : Fin n => if (0 : Fin 2) = 0 then (1 : Fin 2) else 0) = (fun _ => 1) := by
        funext _; simp
      rw [h0flip]
      congr 1
      rw [Finset.sum_eq_single (fun _ : Fin n => (1 : Fin 2))]
      · have h1flip : (fun k : Fin n => if (1 : Fin 2) = 0 then (1 : Fin 2) else 0) = (fun _ => 0) := by
          funext _; simp
        rw [h1flip]
      · intro s hs hne1
        have hne0 : s ≠ (fun _ : Fin n => (0 : Fin 2)) := (Finset.mem_erase.mp hs).1
        simp [ghzVec, hne0, hne1]
      · intro hmem; exfalso; exact hmem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)
    rw [hsplit]
    simp only [ghzVec, ↓reduceIte, h01.symm, star_mul']
    have hstar_exp : star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-(Complex.I * (φ : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
    rw [hstar_exp]
    have hcos : (Real.cos φ : ℂ) =
        (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]; ring_nf
    rw [hcos]
    have hcomm : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [mul_comm, hinv_sq]
    calc star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ↑φ)) +
          star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ↑φ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        = (star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ↑φ) + Complex.exp (-(Complex.I * ↑φ))) := by ring
      _ = (Complex.exp (Complex.I * ↑φ) + Complex.exp (-(Complex.I * ↑φ))) / 2 := by
          rw [hcomm, div_eq_inv_mul]

/-- **Eq. (7) of arXiv:1002.3839v2 (Finitely Correlated Operator Space Dimension Bound, p. 4)**:
For any bipartite pure state `|Ψ⟩ = ∑_{a : Fin D} |u_a⟩ ⊗ |v_a⟩` of Schmidt rank `≤ D` (in
particular, any MPS across a left–right bipartition `L | R`), the conditioned operator space
`{Tr_R(|Ψ⟩⟨Ψ| (I_L ⊗ A_R)) | A_R ∈ B(R)}` is spanned by at most `D²` operators, so its complex
dimension satisfies `Module.finrank ℂ (LinearMap.range Φ) ≤ D ^ 2`. -/
theorem fcs_operator_space_dim_le_sq {L R : Type*} [Fintype L] [Fintype R]
    {D : ℕ} (u : Fin D → L → ℂ) (v : Fin D → R → ℂ) :
    let ψ : L × R → ℂ := fun p => ∑ a : Fin D, u a p.1 * v a p.2
    let condMap : Matrix R R ℂ →ₗ[ℂ] Matrix L L ℂ :=
      { toFun := fun AR => Matrix.of fun l₁ l₂ =>
          ∑ r₁ : R, ∑ r₂ : R, ψ (l₁, r₁) * star (ψ (l₂, r₂)) * AR r₂ r₁
        map_add' := fun A B => by
          ext l₁ l₂
          simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c A => by
          ext l₁ l₂
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring }
    Module.finrank ℂ (LinearMap.range condMap) ≤ D ^ 2 := by
  intro ψ condMap
  let E : Fin D × Fin D → Matrix L L ℂ := fun p =>
    Matrix.of fun l₁ l₂ => u p.1 l₁ * star (u p.2 l₂)
  let W : Submodule ℂ (Matrix L L ℂ) := Submodule.span ℂ (Set.range E)
  have hle : LinearMap.range condMap ≤ W := by
    rintro _ ⟨AR, rfl⟩
    let coeff : Fin D × Fin D → ℂ := fun p =>
      ∑ r₁ : R, ∑ r₂ : R, v p.1 r₁ * star (v p.2 r₂) * AR r₂ r₁
    have hEq : condMap AR = ∑ p : Fin D × Fin D, coeff p • E p := by
      ext l₁ l₂
      simp only [condMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, E, coeff, ψ, Fintype.sum_prod_type]
      -- Expand both sides as quadruple sums over `r₁, r₂, a, b`:
      have hlhs : ∀ r₁ r₂ : R,
          (∑ a : Fin D, u a l₁ * v a r₁) * star (∑ b : Fin D, u b l₂ * v b r₂) * AR r₂ r₁ =
          ∑ a : Fin D, ∑ b : Fin D,
            (v a r₁ * star (v b r₂) * AR r₂ r₁) * (u a l₁ * star (u b l₂)) := by
        intro r₁ r₂
        rw [star_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by rw [star_mul']; ring
      simp_rw [hlhs]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext r₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext r₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_mul]
    rw [hEq]
    exact Submodule.sum_mem W fun p _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨p, rfl⟩)
  calc Module.finrank ℂ (LinearMap.range condMap)
      ≤ Module.finrank ℂ W := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (Fin D × Fin D → ℂ) := by
        have hW : W = LinearMap.range (Fintype.linearCombination ℂ E) := by
          rw [Fintype.range_linearCombination]
        rw [hW]
        exact LinearMap.finrank_range_le (Fintype.linearCombination ℂ E)
    _ = D ^ 2 := by simp [sq]

/-! ## Section 6: Trace-Norm vs. HS Conversion & High-Probability Polynomial Sample Complexity -/

/-- For any Hermitian matrix `Δ : Matrix ι ι ℂ`, its trace norm is bounded by
`√|ι|` times its Hilbert–Schmidt norm:
`Δ.traceNorm ≤ √|ι| · √(∑ i j, ‖Δ i j‖²)`. -/
theorem traceNorm_le_sqrt_card_mul_hsNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δ : Matrix ι ι ℂ} (hΔ : Δ.IsHermitian) :
    Δ.traceNorm ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (∑ i : ι, ∑ j : ι, Complex.normSq (Δ i j)) := by
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hΔ]
  have hsq_sum : ∑ i : ι, (hΔ.eigenvalues i) ^ 2 = ∑ i : ι, ∑ j : ι, Complex.normSq (Δ i j) := by
    let V : Matrix ι ι ℂ := (hΔ.eigenvectorUnitary : Matrix ι ι ℂ)
    have hV'V : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hΔ.eigenvectorUnitary.2
    have hspec : Δ = V * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Vᴴ := by
      simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hΔ.spectral_theorem
    have htr1 : (Δ * Δᴴ).trace.re = ∑ i : ι, ∑ j : ι, Complex.normSq (Δ i j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have htr2 : (Δ * Δᴴ).trace.re = ∑ i : ι, (hΔ.eigenvalues i) ^ 2 := by
      rw [hΔ.eq]
      conv_lhs => arg 1; arg 1; rw [hspec]
      have hmul : V * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Vᴴ *
          (V * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Vᴴ) =
          V * Matrix.diagonal (fun i => ((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
        calc V * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Vᴴ *
              (V * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Vᴴ)
            = V * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * (Vᴴ * V) *
              Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * (Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ))) * Vᴴ := by
              rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun i => ((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp only [Matrix.diagonal_apply_eq]; push_cast; ring
              · simp [Matrix.diagonal_apply_ne _ hij]
      rw [hmul, Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    rw [← htr2, htr1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => |hΔ.eigenvalues i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs, hsq_sum] at hcs
  have hnn : 0 ≤ ∑ i : ι, |hΔ.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

/-- **High-Probability Polynomial Sample Complexity for H-MPS Tomography (pp. 1–2 & footnote [22]
of arXiv:1002.3839v2)**:
Consider `m ≥ 1` local `2k`-qudit blocks (each of Hilbert-space dimension `d_loc = d^(2k) ≥ 1`),
each expanded in an orthonormal Hermitian operator basis `{B_α}_{α : Fin (d_loc^2)}`
(`Tr(B_α B_β) = δ_{α,β}`) with expectation values `c_{j,α} = 2 p_{j,α} - 1` (`p_{j,α} ∈ [0, 1]`)
estimated by `M ≥ 1` i.i.d. Bernoulli(`p_{j,α}`) shots via `SingleCopy09.empFreq`.
1. **Deterministic local trace-norm reconstruction**: whenever every empirical probability satisfies
   `|p̂_{j,α} - p_{j,α}| ≤ δ₀` with `δ₀ = ε_loc / (2 * d_loc * √d_loc)`, the Hermitian linear
   inversion estimate `σ_j = ∑_α (2 p̂_{j,α} - 1) • B_α` satisfies Eq. (1):
   `(ρ_j - σ_j).traceNorm ≤ ε_loc`.
2. **Hoeffding + union bound**: if
   `(2 * (d_loc : ℝ)^3 / ε_loc^2) * log (2 * m * d_loc^2 / η) ≤ M`
   (for `0 < ε_loc`, `0 < η`), then the union-bound failure probability over all `m * d_loc^2`
   local observables is at most `η`, so Eq. (1) holds simultaneously for all `m` blocks with
   confidence `≥ 1 - η`, using total copy budget `N_tot = m * d_loc^2 * M` — polynomial in `m`
   (hence in system size `n`) for fixed local dimension `d` and block length `k`. -/
theorem hmps_poly_sample_complexity {m d_loc M : ℕ}
    (hm : 0 < m) (hd : 0 < d_loc) (hM : 0 < M)
    (B : Fin (d_loc ^ 2) → Matrix (Fin d_loc) (Fin d_loc) ℂ)
    (hBherm : ∀ α, (B α).IsHermitian)
    (hBorth : ∀ α β, (B α * B β).trace = if α = β then 1 else 0)
    (p : Fin m → Fin (d_loc ^ 2) → ℝ)
    (hp0 : ∀ j α, 0 ≤ p j α) (hp1 : ∀ j α, p j α ≤ 1)
    {ε_loc η : ℝ} (hε : 0 < ε_loc) (hη : 0 < η) :
    let δ₀ : ℝ := ε_loc / (2 * (d_loc : ℝ) * Real.sqrt (d_loc : ℝ))
    (∀ (j : Fin m) (p_hat : Fin (d_loc ^ 2) → ℝ),
      (∀ α, |p_hat α - p j α| ≤ δ₀) →
      let ρ_j := ∑ α : Fin (d_loc ^ 2), ((2 * p j α - 1 : ℝ) : ℂ) • B α
      let σ_j := ∑ α : Fin (d_loc ^ 2), ((2 * p_hat α - 1 : ℝ) : ℂ) • B α
      (ρ_j - σ_j).traceNorm ≤ ε_loc) ∧
    ((2 * (d_loc : ℝ) ^ 3 / ε_loc ^ 2) *
        Real.log (2 * (m : ℝ) * (d_loc : ℝ) ^ 2 / η) ≤ (M : ℝ) →
      (∑ j : Fin m, ∑ α : Fin (d_loc ^ 2),
        ∑ ω : Fin M → Bool,
          if δ₀ ≤ |SingleCopy09.empFreq ω - p j α| then SingleCopy09.iidBernoulliProb (p j α) ω else 0) ≤ η) := by
  intro δ₀
  have hd_pos : (0 : ℝ) < (d_loc : ℝ) := Nat.cast_pos.mpr hd
  have hsd_pos : (0 : ℝ) < Real.sqrt (d_loc : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  refine ⟨?_, ?_⟩
  · -- Part 1: Trace-norm reconstruction from per-observable accuracy `δ₀`:
    intro j p_hat hacc ρ_j σ_j
    let Δ : Matrix (Fin d_loc) (Fin d_loc) ℂ := ρ_j - σ_j
    have hΔ_eq : Δ = ∑ α : Fin (d_loc ^ 2), ((2 * (p j α - p_hat α) : ℝ) : ℂ) • B α := by
      dsimp only [Δ, ρ_j, σ_j]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← sub_smul]
      congr 1; push_cast; ring
    have hΔ_herm : Δ.IsHermitian := by
      rw [hΔ_eq]
      show (∑ α : Fin (d_loc ^ 2), ((2 * (p j α - p_hat α) : ℝ) : ℂ) • B α)ᴴ = _
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun α _ => by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hBherm α).eq]
    have hhs_eq : ∑ a : Fin d_loc, ∑ b : Fin d_loc, Complex.normSq (Δ a b) =
        ∑ α : Fin (d_loc ^ 2), (2 * (p j α - p_hat α)) ^ 2 := by
      have h1 : (Δ * Δᴴ).trace.re = ∑ a : Fin d_loc, ∑ b : Fin d_loc, Complex.normSq (Δ a b) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have h2 : (Δ * Δᴴ).trace = ∑ α : Fin (d_loc ^ 2), (((2 * (p j α - p_hat α)) ^ 2 : ℝ) : ℂ) := by
        rw [hΔ_herm.eq, hΔ_eq, Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum]
        rw [Finset.sum_eq_single α]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, hBorth α α]
          simp only [↓reduceIte, smul_eq_mul, mul_one]
          push_cast; ring
        · intro β _ hβα
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, hBorth α β]
          simp [Ne.symm hβα]
        · intro hmem; exact absurd (Finset.mem_univ α) hmem
      rw [← h1, h2, Complex.re_sum]
      refine Finset.sum_congr rfl fun α _ => Complex.ofReal_re _
    have hhs_le : ∑ a : Fin d_loc, ∑ b : Fin d_loc, Complex.normSq (Δ a b) ≤
        (d_loc : ℝ) ^ 2 * (2 * δ₀) ^ 2 := by
      rw [hhs_eq]
      calc ∑ α : Fin (d_loc ^ 2), (2 * (p j α - p_hat α)) ^ 2
          ≤ ∑ _α : Fin (d_loc ^ 2), (2 * δ₀) ^ 2 := by
            refine Finset.sum_le_sum fun α _ => ?_
            have h1 : |2 * (p j α - p_hat α)| ≤ 2 * δ₀ := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm]
              linarith [hacc α]
            rw [← sq_abs (2 * (p j α - p_hat α))]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (d_loc : ℝ) ^ 2 * (2 * δ₀) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have htr := traceNorm_le_sqrt_card_mul_hsNorm hΔ_herm
    simp only [Fintype.card_fin] at htr
    have hbound : Real.sqrt (d_loc : ℝ) * Real.sqrt ((d_loc : ℝ) ^ 2 * (2 * δ₀) ^ 2) = ε_loc := by
      have hsq : (d_loc : ℝ) ^ 2 * (2 * δ₀) ^ 2 = ((d_loc : ℝ) * (2 * δ₀)) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by positivity)]
      dsimp only [δ₀]
      field_simp [ne_of_gt hd_pos, ne_of_gt hsd_pos]
    calc Δ.traceNorm
        ≤ Real.sqrt (d_loc : ℝ) * Real.sqrt (∑ a, ∑ b, Complex.normSq (Δ a b)) := htr
      _ ≤ Real.sqrt (d_loc : ℝ) * Real.sqrt ((d_loc : ℝ) ^ 2 * (2 * δ₀) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhs_le) (Real.sqrt_nonneg _)
      _ = ε_loc := hbound
  · -- Part 2: Hoeffding + union bound across all `m * d_loc^2` local observables:
    intro hM_ge
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have htot_pos : (0 : ℝ) < 2 * (m : ℝ) * (d_loc : ℝ) ^ 2 / η := by positivity
    have hδ₀_sq : 2 * δ₀ ^ 2 = ε_loc ^ 2 / (2 * (d_loc : ℝ) ^ 3) := by
      dsimp only [δ₀]
      have hsq : Real.sqrt (d_loc : ℝ) ^ 2 = (d_loc : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
      rw [div_pow, mul_pow, mul_pow, hsq]
      field_simp [ne_of_gt hd_pos]
    have hexp_le : 2 * Real.exp (-2 * (M : ℝ) * δ₀ ^ 2) ≤ η / ((m : ℝ) * (d_loc : ℝ) ^ 2) := by
      have harg : Real.log (2 * (m : ℝ) * (d_loc : ℝ) ^ 2 / η) ≤ 2 * (M : ℝ) * δ₀ ^ 2 := by
        have hmul : 2 * (M : ℝ) * δ₀ ^ 2 = (M : ℝ) * (ε_loc ^ 2 / (2 * (d_loc : ℝ) ^ 3)) := by
          linarith [congrArg ((M : ℝ) * ·) hδ₀_sq]
        rw [hmul]
        have hpos_coeff : 0 < ε_loc ^ 2 / (2 * (d_loc : ℝ) ^ 3) := by positivity
        have h1 := mul_le_mul_of_nonneg_right hM_ge (le_of_lt hpos_coeff)
        have hcancel : (2 * (d_loc : ℝ) ^ 3 / ε_loc ^ 2) *
            Real.log (2 * (m : ℝ) * (d_loc : ℝ) ^ 2 / η) *
            (ε_loc ^ 2 / (2 * (d_loc : ℝ) ^ 3)) =
            Real.log (2 * (m : ℝ) * (d_loc : ℝ) ^ 2 / η) := by
          field_simp [ne_of_gt hd_pos, ne_of_gt hε]
        linarith
      have h2 : Real.exp (-2 * (M : ℝ) * δ₀ ^ 2) ≤
          Real.exp (-Real.log (2 * (m : ℝ) * (d_loc : ℝ) ^ 2 / η)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log htot_pos] at h2
      have h3 : 2 * (2 * (m : ℝ) * (d_loc : ℝ) ^ 2 / η)⁻¹ = η / ((m : ℝ) * (d_loc : ℝ) ^ 2) := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hd_pos, ne_of_gt hη]
      linarith
    calc (∑ j : Fin m, ∑ α : Fin (d_loc ^ 2),
          ∑ ω : Fin M → Bool,
            if δ₀ ≤ |SingleCopy09.empFreq ω - p j α| then SingleCopy09.iidBernoulliProb (p j α) ω else 0)
        ≤ ∑ j : Fin m, ∑ α : Fin (d_loc ^ 2), 2 * Real.exp (-2 * (M : ℝ) * δ₀ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun α _ =>
            SingleCopy09.hoeffding_eq4 hM (hp0 j α) (hp1 j α) hδ₀_pos
      _ ≤ ∑ _j : Fin m, ∑ _α : Fin (d_loc ^ 2), (η / ((m : ℝ) * (d_loc : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hexp_le
      _ = η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          field_simp [ne_of_gt hm_pos, ne_of_gt hd_pos]

end QatlibQuantumMeasurement.Papers.HeraldedQST10
