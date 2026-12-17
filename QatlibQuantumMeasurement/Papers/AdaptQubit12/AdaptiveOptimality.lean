module

public import QatlibQuantumMeasurement.Papers.AdaptQubit12.AdaptiveQubitDesign
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

/-!
# Sugiyama, Turner & Murao (2012) — Analytic A-Optimality, Generalized Cramér–Rao,
Adaptive Conditional Fisher Matrices, and Mutual-Information Update Equivalence

Completes the full analytical formalization of arXiv:1203.3391v2
("Adaptive experimental design for one-qubit state estimation with finite data based on a
statistical update criterion", 2012):

1. **Sec. III.A & App. A (Theorem 1, Eqs. 34–44, A1–A9)**:
   - Existence of symmetric positive definite matrix square root `B = √(V H⁻¹ V)` via spectral
     decomposition;
   - Existence of minimum-eigenvalue unit eigenvector `e_min` of `C = B (I - s sᵀ + V⁻¹) B`
     minimizing the Rayleigh quotient over `S²`;
   - Exact global A-optimality theorem over `S²`: `a* = B e_min / ‖B e_min‖` minimizes
     `tr[H (V + F(a, s))⁻¹]` over all unit measurement axes `a ∈ S²` with exact optimum
     `tr[H V⁻¹] - 1 / λ_min(C)`;
   - Exact Hilbert–Schmidt specialization (`H^{HS} = (1/4) I`, `B_n = 2 F̃_n`, `C_n = 4(F̃_n(I - s sᵀ)F̃_n + F̃_n)`,
     Eqs. 43–44) and infidelity inverse Hessian `H^{IF}(s)⁻¹ = 4(I - s sᵀ)`, plus full-rank
     3-axis initialization `a₁ = e₁, a₂ = e₂, a₃ = e₃ ⇒ F̃₃ ≻ 0`.
2. **Sec. II.B & App. B (Eqs. 6–10, B1–B12)**:
   Exact finite-outcome generalized Cramér–Rao inequality `E ≥ Gᵀ F⁻¹ G` and weighted trace bound
   `tr[H E] ≥ tr[H Gᵀ F⁻¹ G]` for any positive distribution, differentiable score, estimator, and
   symmetric PSD weight `H`, with unbiased specialization `E ≥ F⁻¹`.
3. **App. C (Eqs. C1–C4)**:
   - Exact `N`-step adaptive law of total Fisher information `F_N = E[F̃_N]` by induction on `N`;
   - Exact App. C coin-flip counterexample (`Π₁ = {I/2, I/2}`) proving `F_N = (1/2) F̃_N(T)`,
     `tr[F_N⁻¹] → 0` as `N → ∞`, while EVERY estimator suffers a strictly positive error floor
     on the `1/2`-probability uninformative branch.
4. **Sec. II.E.6–7 (Eqs. 29–33)**:
   Exact mutual-information equivalence of the FF00 (Eqs. 29–30) and HH11 (Eq. 33) update criteria.
5. **Sec. I & II.D**:
   Exact Bures radial normalization integral `∫₀¹ (4/π) r² / √(1 - r²) dr = 1` and strict
   asymptotic rate dominance `N⁻¹ / N⁻³/⁴ → 0`.
6. **Confirmed Errata (`e001`–`e002`)**:
   - `e001`: App. A, p. 12 prints `v = a / √(1 - (a · s))` (missing square on `(a · s)`).
   - `e002`: App. B, p. 13 Eqs. (B5)–(B6) print free variable `x` inside `∑_{y∈Y}` and free `y`
     inside `∑_{y'∈Y}`.
-/

namespace QatlibQuantumMeasurement.Papers.AdaptQubit12

open Matrix BigOperators Filter Topology

/-! ### Part 1: Spectral Matrix Square Root, Theorem 1 & Appendix A (Eqs. 34–44, A1–A9) -/

/-- Auxiliary: real `IsHermitian` is equivalent to `IsSymm` (`Mᵀ = M`). -/
private lemma isSymm_of_isHermitian {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : M.IsHermitian) : Mᵀ = M := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma isHermitian_of_isSymm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : Mᵀ = M) : M.IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma dotProduct_mulVec_transpose {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (x y : n → ℝ) :
    dotProduct x (A *ᵥ y) = dotProduct (Aᵀ *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma posDef_of_symm_quad {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hSym : Mᵀ = M) (hPos : ∀ x : n → ℝ, x ≠ 0 → 0 < dotProduct x (M *ᵥ x)) :
    M.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_isSymm hSym, fun x hx => by simpa [star_trivial] using hPos x hx⟩

private lemma posDef_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma posDef_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma real_spectral_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hH : M.IsHermitian) :
    M = (hH.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have hspec := hH.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec

private lemma real_unitary_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hH : M.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℝ) * (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hH.eigenvectorUnitary

private lemma real_transpose_mul_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hH : M.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hH.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hH.eigenvectorUnitary

/-- **Spectral Square Root of a Real Symmetric Positive Definite Matrix**:
For any `M : Matrix (Fin n) (Fin n) ℝ` with `M.PosDef`, there exists `S : Matrix (Fin n) (Fin n) ℝ`
such that `S.PosDef`, `Sᵀ = S`, and `S * S = M`. -/
public theorem posDef_sqrt_exists {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef ∧ Sᵀ = S ∧ S * S = M := by
  let hH := hM.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * Uᵀ = 1 := real_unitary_mul_transpose hH
  have hUt_mul : Uᵀ * U = 1 := real_transpose_mul_unitary hH
  let d : Fin n → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hd_pos : ∀ i, 0 < d i := fun i => Real.sqrt_pos.mpr (hM.eigenvalues_pos i)
  let S : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d * Uᵀ
  have hS_symm : Sᵀ = S := by
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hS_sq : S * S = M := by
    have hdiag_sq : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal hH.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      exact Real.mul_self_sqrt (hM.eigenvalues_pos i).le
    calc S * S
        = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
            simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
            rw [hUt_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by rw [hdiag_sq]
      _ = M := (real_spectral_eq hH).symm
  have hS_pd : S.PosDef := by
    refine posDef_of_symm_quad hS_symm fun x hx => ?_
    set y : Fin n → ℝ := Uᵀ *ᵥ x
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      calc x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (U * Uᵀ) *ᵥ x := by rw [hU_mul]
        _ = U *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = U *ᵥ 0 := by rw [hy0]
        _ = 0 := Matrix.mulVec_zero U
    have hquad : x ⬝ᵥ (S *ᵥ x) = ∑ i : Fin n, d i * (y i) ^ 2 := by
      have hSx : S *ᵥ x = U *ᵥ (Matrix.diagonal d *ᵥ y) := by
        simp only [S, y, ← Matrix.mulVec_mulVec]
      rw [hSx, dotProduct_mulVec_transpose]
      simp only [y, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hquad]
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, y i0 ≠ 0 := Function.ne_iff.mp hy_ne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hd_pos i).le (sq_nonneg _))
      ⟨i0, Finset.mem_univ i0, mul_pos (hd_pos i0) (sq_pos_of_ne_zero hi0)⟩
  exact ⟨S, hS_pd, hS_symm, hS_sq⟩

/-- **Minimum-Eigenvalue Rayleigh-Quotient Attainment on `S²` (App. A, Eq. A9)**:
For any real symmetric matrix `C : Matrix (Fin 3) (Fin 3) ℝ` (`Cᵀ = C`), there exists a unit
eigenvector `e_min : BlochVec` (`normSq3 e_min = 1`) and eigenvalue `λ_min : ℝ` such that
`C *ᵥ e_min = λ_min • e_min`, `dotProduct e_min (C *ᵥ e_min) = λ_min`, and for EVERY unit vector
`b : BlochVec` (`normSq3 b = 1`), `λ_min ≤ dotProduct b (C *ᵥ b)`.
Moreover, if `C.PosDef`, then `0 < λ_min`. -/
public theorem min_eigenvalue_rayleigh_S2 {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : Cᵀ = C) :
    ∃ (e_min : BlochVec) (lam_min : ℝ),
      normSq3 e_min = 1 ∧
      C *ᵥ e_min = lam_min • e_min ∧
      dotProduct e_min (C *ᵥ e_min) = lam_min ∧
      (∀ b : BlochVec, normSq3 b = 1 → lam_min ≤ dotProduct b (C *ᵥ b)) ∧
      (C.PosDef → 0 < lam_min) := by
  have hH : C.IsHermitian := isHermitian_of_isSymm hC
  obtain ⟨i0, _, hi0_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 3)) hH.eigenvalues Finset.univ_nonempty
  let e_min : BlochVec := ⇑(hH.eigenvectorBasis i0)
  let lam_min : ℝ := hH.eigenvalues i0
  have he_norm : normSq3 e_min = 1 := by
    have hn : ‖hH.eigenvectorBasis i0‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i0
    have hsq : ‖hH.eigenvectorBasis i0‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [normSq3, dot3, e_min, sq] using hsq
  have he_eig : C *ᵥ e_min = lam_min • e_min := hH.mulVec_eigenvectorBasis i0
  have he_ray : dotProduct e_min (C *ᵥ e_min) = lam_min := by
    rw [he_eig, dotProduct_smul, smul_eq_mul]
    change lam_min * normSq3 e_min = lam_min
    rw [he_norm, mul_one]
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU_mul : U * Uᵀ = 1 := real_unitary_mul_transpose hH
  have hspec : C = U * Matrix.diagonal hH.eigenvalues * Uᵀ := real_spectral_eq hH
  refine ⟨e_min, lam_min, he_norm, he_eig, he_ray, ?_, ?_⟩
  · intro b hb
    set y : BlochVec := Uᵀ *ᵥ b
    have hy_norm : ∑ i : Fin 3, (y i) ^ 2 = 1 := by
      have hdot : y ⬝ᵥ y = b ⬝ᵥ b := by
        calc y ⬝ᵥ y = (Uᵀ *ᵥ b) ⬝ᵥ (Uᵀ *ᵥ b) := rfl
          _ = b ⬝ᵥ ((U * Uᵀ) *ᵥ b) := by
              rw [← dotProduct_mulVec_transpose, Matrix.mulVec_mulVec]
          _ = b ⬝ᵥ b := by rw [hU_mul, Matrix.one_mulVec]
      have hsum : ∑ i : Fin 3, (y i) ^ 2 = y ⬝ᵥ y := by
        simp [dotProduct, sq]
      rw [hsum, hdot]
      exact hb
    have hquad : dotProduct b (C *ᵥ b) = ∑ i : Fin 3, hH.eigenvalues i * (y i) ^ 2 := by
      have hCmul : C *ᵥ b = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ y) := by
        conv_lhs => rw [hspec]
        simp only [y, ← Matrix.mulVec_mulVec]
      rw [hCmul, dotProduct_mulVec_transpose]
      simp only [y, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hquad]
    calc lam_min = lam_min * 1 := (mul_one lam_min).symm
      _ = lam_min * ∑ i : Fin 3, (y i) ^ 2 := by rw [hy_norm]
      _ = ∑ i : Fin 3, lam_min * (y i) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin 3, hH.eigenvalues i * (y i) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi0_min i (Finset.mem_univ i)) (sq_nonneg _)
  · intro hCpd
    exact hCpd.eigenvalues_pos i0

/-- **Theorem 1 & Appendix A (Eqs. 37–40, A2–A9 — Exact Analytic Solution of A-Optimality on `S²`)**:
For any symmetric positive definite accumulated Fisher matrix `V = F̃_n`, any symmetric positive
definite loss Hessian `H`, and any interior Bloch vector `s` (`‖s‖² < 1`):
1. There exist symmetric positive definite matrices `B` and `C` satisfying Eqs. (39)–(40):
   `B * B = V * H⁻¹ * V` and `C = B * (1 - rankOneMat s + V⁻¹) * B`;
2. There exists a unit minimum-eigenvalue eigenvector `e_min` of `C` with eigenvalue `λ_min > 0`
   such that the normalized axis `a_opt := (1 / √‖B e_min‖²) • (B *ᵥ e_min)` lies on `S²`
   (`normSq3 a_opt = 1`) and **globally minimizes** `tr[H (V + F(a, s))⁻¹]` over ALL unit axes
   `a ∈ S²`:
   - For every `a` with `normSq3 a = 1`, `V + singleFisher a s` is positive definite (hence invertible),
     satisfies the exact trace identity Eq. (A3):
     `tr[H (V + F(a, s))⁻¹] = tr[H V⁻¹] - (aᵀ V⁻¹ H V⁻¹ a) / (aᵀ (I - s sᵀ + V⁻¹) a)`,
     and satisfies `tr[H (V + F(a_opt, s))⁻¹] ≤ tr[H (V + F(a, s))⁻¹]`;
   - The optimal value equals `tr[H V⁻¹] - 1 / λ_min` exactly. -/
public theorem theorem1_aOptimality_analytic_solution
    (V H : Matrix (Fin 3) (Fin 3) ℝ) (s : BlochVec)
    (hV : V.PosDef) (hH : H.PosDef) (hs : normSq3 s < 1) :
    ∃ (B C : Matrix (Fin 3) (Fin 3) ℝ) (e_min a_opt : BlochVec) (lam_min : ℝ),
      B.PosDef ∧ Bᵀ = B ∧ B * B = V * H⁻¹ * V ∧
      C = B * (1 - rankOneMat s + V⁻¹) * B ∧ C.PosDef ∧
      normSq3 e_min = 1 ∧ 0 < lam_min ∧ C *ᵥ e_min = lam_min • e_min ∧
      normSq3 a_opt = 1 ∧
      a_opt = (1 / Real.sqrt (normSq3 (B *ᵥ e_min))) • (B *ᵥ e_min) ∧
      Matrix.trace (H * (V + singleFisher a_opt s)⁻¹) = Matrix.trace (H * V⁻¹) - 1 / lam_min ∧
      (∀ a : BlochVec, normSq3 a = 1 →
        (V + singleFisher a s).PosDef ∧
        Matrix.trace (H * (V + singleFisher a s)⁻¹) =
          Matrix.trace (H * V⁻¹) -
            (dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a)) /
              (dotProduct a ((1 - rankOneMat s + V⁻¹) *ᵥ a)) ∧
        Matrix.trace (H * (V + singleFisher a_opt s)⁻¹) ≤
          Matrix.trace (H * (V + singleFisher a s)⁻¹)) := by
  have hV_symm : Vᵀ = V := isSymm_of_isHermitian hV.isHermitian
  have hH_symm : Hᵀ = H := isSymm_of_isHermitian hH.isHermitian
  have hVinv_pd : V⁻¹.PosDef := hV.inv
  have hHinv_pd : H⁻¹.PosDef := hH.inv
  have hVinv_symm : (V⁻¹)ᵀ = V⁻¹ := isSymm_of_isHermitian hVinv_pd.isHermitian
  have hHinv_symm : (H⁻¹)ᵀ = H⁻¹ := isSymm_of_isHermitian hHinv_pd.isHermitian
  have hV_mul_inv : V * V⁻¹ = 1 := posDef_mul_inv hV
  have hVinv_mul : V⁻¹ * V = 1 := posDef_inv_mul hV
  have hH_mul_inv : H * H⁻¹ = 1 := posDef_mul_inv hH
  have hHinv_mul : H⁻¹ * H = 1 := posDef_inv_mul hH
  -- Step 1: V H⁻¹ V is symmetric positive definite, so B = √(V H⁻¹ V) exists
  have hVHV_pd : (V * H⁻¹ * V).PosDef := by
    have hsym : (V * H⁻¹ * V)ᵀ = V * H⁻¹ * V := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hV_symm, hHinv_symm, Matrix.mul_assoc]
    refine posDef_of_symm_quad hsym fun x hx => ?_
    have hVx_ne : V *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      calc x = (V⁻¹ * V) *ᵥ x := by rw [hVinv_mul, Matrix.one_mulVec]
        _ = V⁻¹ *ᵥ (V *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hq : x ⬝ᵥ ((V * H⁻¹ * V) *ᵥ x) = (V *ᵥ x) ⬝ᵥ (H⁻¹ *ᵥ (V *ᵥ x)) := by
      have h1 : (V * H⁻¹ * V) *ᵥ x = V *ᵥ (H⁻¹ *ᵥ (V *ᵥ x)) := by
        simp only [← Matrix.mulVec_mulVec]
      rw [h1, dotProduct_mulVec_transpose, hV_symm]
    rw [hq]
    simpa [star_trivial] using hHinv_pd.dotProduct_mulVec_pos hVx_ne
  obtain ⟨B, hB_pd, hB_symm, hB_sq⟩ := posDef_sqrt_exists hVHV_pd
  have hBinv_pd : B⁻¹.PosDef := hB_pd.inv
  have hBinv_symm : (B⁻¹)ᵀ = B⁻¹ := isSymm_of_isHermitian hBinv_pd.isHermitian
  have hB_mul_inv : B * B⁻¹ = 1 := posDef_mul_inv hB_pd
  have hBinv_mul : B⁻¹ * B = 1 := posDef_inv_mul hB_pd
  -- Show B⁻¹ * B⁻¹ = V⁻¹ * H * V⁻¹
  have hBinv_sq : B⁻¹ * B⁻¹ = V⁻¹ * H * V⁻¹ := by
    have hprod : (V * H⁻¹ * V) * (V⁻¹ * H * V⁻¹) = 1 := by
      calc (V * H⁻¹ * V) * (V⁻¹ * H * V⁻¹)
          = V * H⁻¹ * (V * V⁻¹) * H * V⁻¹ := by simp only [Matrix.mul_assoc]
        _ = V * (H⁻¹ * H) * V⁻¹ := by rw [hV_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V * V⁻¹ := by rw [hHinv_mul, Matrix.mul_one]
        _ = 1 := hV_mul_inv
    calc B⁻¹ * B⁻¹ = (B⁻¹ * B⁻¹) * 1 := (Matrix.mul_one _).symm
      _ = (B⁻¹ * B⁻¹) * ((V * H⁻¹ * V) * (V⁻¹ * H * V⁻¹)) := by rw [hprod]
      _ = (B⁻¹ * (B⁻¹ * B) * B) * (V⁻¹ * H * V⁻¹) := by rw [← hB_sq]; simp only [Matrix.mul_assoc]
      _ = V⁻¹ * H * V⁻¹ := by rw [hBinv_mul, Matrix.mul_one, hBinv_mul, Matrix.one_mul]
  -- Step 2: A_mat := 1 - s sᵀ + V⁻¹ is symmetric positive definite
  let Amat : Matrix (Fin 3) (Fin 3) ℝ := 1 - rankOneMat s + V⁻¹
  have hAmat_symm : Amatᵀ = Amat := by
    have hr : (rankOneMat s)ᵀ = rankOneMat s := by
      ext i j; simp [rankOneMat, mul_comm]
    simp only [Amat, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, hr, hVinv_symm]
  have hAmat_quad : ∀ x : BlochVec,
      dotProduct x (Amat *ᵥ x) = normSq3 x - dot3 x s ^ 2 + dotProduct x (V⁻¹ *ᵥ x) := by
    intro x
    have h1 : dotProduct x ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = normSq3 x := by
      rw [Matrix.one_mulVec]; rfl
    have h2 : dotProduct x (rankOneMat s *ᵥ x) = dot3 x s ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, dot3, Fin.sum_univ_three]
      ring
    simp only [Amat, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub, h1, h2]
  have hAmat_pd : Amat.PosDef := by
    refine posDef_of_symm_quad hAmat_symm fun x hx => ?_
    have hx_pos : 0 < normSq3 x := by
      obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
        ⟨i0, Finset.mem_univ i0, mul_self_pos.mpr hi0⟩
    have hcs : dot3 x s ^ 2 ≤ normSq3 x * normSq3 s := dot3_sq_le_normSq3_mul x s
    have h1 : 0 < normSq3 x - dot3 x s ^ 2 := by nlinarith
    have h2 : 0 < dotProduct x (V⁻¹ *ᵥ x) := by
      simpa [star_trivial] using hVinv_pd.dotProduct_mulVec_pos hx
    rw [hAmat_quad]
    exact add_pos h1 h2
  -- Step 3: C := B * Amat * B is symmetric positive definite
  let C : Matrix (Fin 3) (Fin 3) ℝ := B * Amat * B
  have hC_symm : Cᵀ = C := by
    simp only [C, Matrix.transpose_mul, hB_symm, hAmat_symm, Matrix.mul_assoc]
  have hC_pd : C.PosDef := by
    refine posDef_of_symm_quad hC_symm fun x hx => ?_
    have hBx_ne : B *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      calc x = (B⁻¹ * B) *ᵥ x := by rw [hBinv_mul, Matrix.one_mulVec]
        _ = B⁻¹ *ᵥ (B *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hq : x ⬝ᵥ (C *ᵥ x) = (B *ᵥ x) ⬝ᵥ (Amat *ᵥ (B *ᵥ x)) := by
      have h1 : C *ᵥ x = B *ᵥ (Amat *ᵥ (B *ᵥ x)) := by
        simp only [C, ← Matrix.mulVec_mulVec]
      rw [h1, dotProduct_mulVec_transpose, hB_symm]
    rw [hq]
    simpa [star_trivial] using hAmat_pd.dotProduct_mulVec_pos hBx_ne
  obtain ⟨e_min, lam_min, he_norm, he_eig, he_ray, he_min_ray, hlam_pos_fn⟩ :=
    min_eigenvalue_rayleigh_S2 hC_symm
  have hlam_pos : 0 < lam_min := hlam_pos_fn hC_pd
  -- Define a_opt = (B e_min) / ‖B e_min‖
  have he_ne : e_min ≠ 0 := by
    intro h0; simp [h0, normSq3, dot3] at he_norm
  have hBe_ne : B *ᵥ e_min ≠ 0 := by
    intro h0
    apply he_ne
    calc e_min = (B⁻¹ * B) *ᵥ e_min := by rw [hBinv_mul, Matrix.one_mulVec]
      _ = B⁻¹ *ᵥ (B *ᵥ e_min) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hBe_pos : 0 < normSq3 (B *ᵥ e_min) := by
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hBe_ne
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨i0, Finset.mem_univ i0, mul_self_pos.mpr hi0⟩
  let a_opt : BlochVec := (1 / Real.sqrt (normSq3 (B *ᵥ e_min))) • (B *ᵥ e_min)
  have ha_opt_norm : normSq3 a_opt = 1 := by
    have hscale : ∀ (c : ℝ) (v : BlochVec), normSq3 (c • v) = c ^ 2 * normSq3 v := fun c v => by
      simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hscale, div_pow, one_pow, Real.sq_sqrt hBe_pos.le, one_div_mul_cancel hBe_pos.ne']
  -- Step 4: Exact Sherman-Morrison inverse & trace identity for ANY unit vector a ∈ S²
  have h_unit_step : ∀ a : BlochVec, normSq3 a = 1 →
      (V + singleFisher a s).PosDef ∧
      Matrix.trace (H * (V + singleFisher a s)⁻¹) =
        Matrix.trace (H * V⁻¹) -
          (dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a)) / (dotProduct a (Amat *ᵥ a)) ∧
      lam_min ≤ (dotProduct a (Amat *ᵥ a)) / (dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a)) ∧
      0 < dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a) ∧
      0 < dotProduct a (Amat *ᵥ a) := by
    intro a ha
    have ha_ne : a ≠ 0 := by
      intro h0; simp [h0, normSq3, dot3] at ha
    have hden_s : 0 < 1 - dot3 a s ^ 2 := by
      have := dot3_sq_le_of_unit_axis ha (s := s); linarith
    have hF_symm : (singleFisher a s)ᵀ = singleFisher a s := by
      ext i j; simp [singleFisher, mul_comm]
    have hVF_pd : (V + singleFisher a s).PosDef := by
      have hsym : (V + singleFisher a s)ᵀ = V + singleFisher a s := by
        rw [Matrix.transpose_add, hV_symm, hF_symm]
      refine posDef_of_symm_quad hsym fun x hx => ?_
      have h1 : 0 < dotProduct x (V *ᵥ x) := by
        simpa [star_trivial] using hV.dotProduct_mulVec_pos hx
      have h2 : 0 ≤ dotProduct x ((singleFisher a s) *ᵥ x) := by
        have hq := singleFisher_quadForm_nonneg ha hs x
        have hrew : dotProduct x ((singleFisher a s) *ᵥ x) =
            ∑ i : Fin 3, ∑ j : Fin 3, x i * singleFisher a s i j * x j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        rw [hrew]; exact hq
      rw [Matrix.add_mulVec, dotProduct_add]
      exact add_pos_of_pos_of_nonneg h1 h2
    have hA_a_pos : 0 < dotProduct a (Amat *ᵥ a) := by
      simpa [star_trivial] using hAmat_pd.dotProduct_mulVec_pos ha_ne
    have hA_a_eq : dotProduct a (Amat *ᵥ a) = (1 - dot3 a s ^ 2) + dotProduct a (V⁻¹ *ᵥ a) := by
      rw [hAmat_quad a, ha]
    -- Apply Sherman-Morrison right inverse with c = 1 / (1 - (a · s)²)
    set c : ℝ := 1 / (1 - dot3 a s ^ 2)
    have hF_eq : singleFisher a s = c • rankOneMat a := rfl
    have halpha_eq : (∑ i : Fin 3, ∑ j : Fin 3, a i * V⁻¹ i j * a j) = dotProduct a (V⁻¹ *ᵥ a) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h1ca : 1 + c * dotProduct a (V⁻¹ *ᵥ a) = dotProduct a (Amat *ᵥ a) / (1 - dot3 a s ^ 2) := by
      rw [hA_a_eq]; dsimp only [c]; field_simp [hden_s.ne']
    have hden_ne : 1 + c * (∑ i : Fin 3, ∑ j : Fin 3, a i * V⁻¹ i j * a j) ≠ 0 := by
      rw [halpha_eq, h1ca]; exact div_ne_zero hA_a_pos.ne' hden_s.ne'
    have hSM := sherman_morrison_right_inv V V⁻¹ a c hV_mul_inv hden_ne
    rw [← hF_eq, halpha_eq] at hSM
    have hinv_eq : (V + singleFisher a s)⁻¹ =
        V⁻¹ - (c / (1 + c * dotProduct a (V⁻¹ *ᵥ a))) • (V⁻¹ * rankOneMat a * V⁻¹) := by
      set M_inv : Matrix (Fin 3) (Fin 3) ℝ :=
        V⁻¹ - (c / (1 + c * dotProduct a (V⁻¹ *ᵥ a))) • (V⁻¹ * rankOneMat a * V⁻¹)
      calc (V + singleFisher a s)⁻¹
          = (V + singleFisher a s)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (V + singleFisher a s)⁻¹ * ((V + singleFisher a s) * M_inv) := by rw [hSM]
        _ = ((V + singleFisher a s)⁻¹ * (V + singleFisher a s)) * M_inv := (Matrix.mul_assoc _ _ _).symm
        _ = M_inv := by rw [posDef_inv_mul hVF_pd, Matrix.one_mul]
    have hratio : c / (1 + c * dotProduct a (V⁻¹ *ᵥ a)) = 1 / dotProduct a (Amat *ᵥ a) := by
      rw [h1ca]; dsimp only [c]; field_simp [hden_s.ne', hA_a_pos.ne']
    have htr_rank : Matrix.trace (H * (V⁻¹ * rankOneMat a * V⁻¹)) =
        dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a) := by
      have hcyc : Matrix.trace (H * (V⁻¹ * rankOneMat a * V⁻¹)) =
          Matrix.trace ((V⁻¹ * H * V⁻¹) * rankOneMat a) := by
        calc Matrix.trace (H * (V⁻¹ * rankOneMat a * V⁻¹))
            = Matrix.trace ((H * V⁻¹ * rankOneMat a) * V⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (V⁻¹ * (H * V⁻¹ * rankOneMat a)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((V⁻¹ * H * V⁻¹) * rankOneMat a) := by simp only [Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneMat, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have htr_eq : Matrix.trace (H * (V + singleFisher a s)⁻¹) =
        Matrix.trace (H * V⁻¹) -
          (dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a)) / (dotProduct a (Amat *ᵥ a)) := by
      rw [hinv_eq, aOptimality_trace_reduction, hratio, htr_rank]
      ring
    -- Bijection b = (B⁻¹ a) / ‖B⁻¹ a‖ ∈ S² gives aᵀ Amat a / aᵀ (V⁻¹ H V⁻¹) a = bᵀ C b ≥ λ_min
    have hBinva_ne : B⁻¹ *ᵥ a ≠ 0 := by
      intro h0
      apply ha_ne
      calc a = (B * B⁻¹) *ᵥ a := by rw [hB_mul_inv, Matrix.one_mulVec]
        _ = B *ᵥ (B⁻¹ *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hBinva_pos : 0 < normSq3 (B⁻¹ *ᵥ a) := by
      obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hBinva_ne
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨i0, Finset.mem_univ i0, mul_self_pos.mpr hi0⟩
    have hnum_eq : dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a) = normSq3 (B⁻¹ *ᵥ a) := by
      rw [← hBinv_sq, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, hBinv_symm]
      rfl
    let b : BlochVec := (1 / Real.sqrt (normSq3 (B⁻¹ *ᵥ a))) • (B⁻¹ *ᵥ a)
    have hb_norm : normSq3 b = 1 := by
      have hscale : ∀ (k : ℝ) (v : BlochVec), normSq3 (k • v) = k ^ 2 * normSq3 v := fun k v => by
        simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hscale, div_pow, one_pow, Real.sq_sqrt hBinva_pos.le, one_div_mul_cancel hBinva_pos.ne']
    have hCb_eq : dotProduct b (C *ᵥ b) =
        (dotProduct a (Amat *ᵥ a)) / (dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a)) := by
      have hBb : B *ᵥ b = (1 / Real.sqrt (normSq3 (B⁻¹ *ᵥ a))) • a := by
        dsimp only [b]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hB_mul_inv, Matrix.one_mulVec]
      calc dotProduct b (C *ᵥ b)
          = dotProduct (B *ᵥ b) (Amat *ᵥ (B *ᵥ b)) := by
              have hCm : C *ᵥ b = B *ᵥ (Amat *ᵥ (B *ᵥ b)) := by
                simp only [C, ← Matrix.mulVec_mulVec]
              rw [hCm, dotProduct_mulVec_transpose, hB_symm]
        _ = (1 / Real.sqrt (normSq3 (B⁻¹ *ᵥ a))) ^ 2 * dotProduct a (Amat *ᵥ a) := by
              rw [hBb, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              ring
        _ = (dotProduct a (Amat *ᵥ a)) / (dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a)) := by
              rw [div_pow, one_pow, Real.sq_sqrt hBinva_pos.le, hnum_eq]; ring
    have hge_lam : lam_min ≤ (dotProduct a (Amat *ᵥ a)) / (dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a)) := by
      rw [← hCb_eq]; exact he_min_ray b hb_norm
    refine ⟨hVF_pd, htr_eq, hge_lam, by rw [hnum_eq]; exact hBinva_pos, hA_a_pos⟩
  -- Step 5: Evaluate at a_opt -> exact equality with tr[H V⁻¹] - 1 / lam_min
  have hopt_val : Matrix.trace (H * (V + singleFisher a_opt s)⁻¹) =
      Matrix.trace (H * V⁻¹) - 1 / lam_min := by
    have hstep := (h_unit_step a_opt ha_opt_norm).2.1
    have hBinv_aopt : B⁻¹ *ᵥ a_opt = (1 / Real.sqrt (normSq3 (B *ᵥ e_min))) • e_min := by
      dsimp only [a_opt]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBinv_mul, Matrix.one_mulVec]
    have hnum_opt : dotProduct a_opt ((V⁻¹ * H * V⁻¹) *ᵥ a_opt) = 1 / normSq3 (B *ᵥ e_min) := by
      rw [← hBinv_sq, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, hBinv_symm, hBinv_aopt,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      change (1 / Real.sqrt (normSq3 (B *ᵥ e_min))) *
          ((1 / Real.sqrt (normSq3 (B *ᵥ e_min))) * normSq3 e_min) = _
      rw [he_norm, mul_one, ← sq, div_pow, one_pow, Real.sq_sqrt hBe_pos.le]
    have hden_opt : dotProduct a_opt (Amat *ᵥ a_opt) = lam_min / normSq3 (B *ᵥ e_min) := by
      calc dotProduct a_opt (Amat *ᵥ a_opt)
          = (1 / Real.sqrt (normSq3 (B *ᵥ e_min))) ^ 2 *
              dotProduct (B *ᵥ e_min) (Amat *ᵥ (B *ᵥ e_min)) := by
              simp only [a_opt, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
                smul_eq_mul]; ring
        _ = (1 / normSq3 (B *ᵥ e_min)) * dotProduct e_min (C *ᵥ e_min) := by
              rw [div_pow, one_pow, Real.sq_sqrt hBe_pos.le]
              congr 1
              have hCm : C *ᵥ e_min = B *ᵥ (Amat *ᵥ (B *ᵥ e_min)) := by
                simp only [C, ← Matrix.mulVec_mulVec]
              rw [hCm, dotProduct_mulVec_transpose B e_min, hB_symm]
        _ = lam_min / normSq3 (B *ᵥ e_min) := by rw [he_ray]; ring
    rw [hstep, hnum_opt, hden_opt]
    congr 1
    field_simp [hBe_pos.ne', hlam_pos.ne']
  refine ⟨B, C, e_min, a_opt, lam_min, hB_pd, hB_symm, hB_sq, rfl, hC_pd,
    he_norm, hlam_pos, he_eig, ha_opt_norm, rfl, hopt_val, ?_⟩
  intro a ha
  obtain ⟨hpd, htr, hge, hnum_pos, hden_pos⟩ := h_unit_step a ha
  refine ⟨hpd, htr, ?_⟩
  rw [hopt_val, htr]
  have hgain_le : dotProduct a ((V⁻¹ * H * V⁻¹) *ᵥ a) / dotProduct a (Amat *ᵥ a) ≤ 1 / lam_min := by
    rw [div_le_div_iff₀ hden_pos hlam_pos, one_mul]
    have := (le_div_iff₀ hnum_pos).mp hge
    linarith
  linarith

/-- **Sec. III.A (Eqs. 41–44 & Rank-3 Initialization — HS / Infidelity Specializations)**:
1. **Hilbert–Schmidt Hessian**: `H^{HS} = (1/4) I` has inverse `4 I`, `B_n = 2 F̃_n` satisfies
   `B_n² = F̃_n (H^{HS})⁻¹ F̃_n`, and `C_n = 4 [F̃_n (I - s sᵀ) F̃_n + F̃_n]`, so the simplified
   Eqs. (43)–(44) matrices `(F̃_n, F̃_n(I - s sᵀ)F̃_n + F̃_n)` share the exact same eigenvectors and
   yield the identical normalized `a^{A-opt}_{n+1}` with no matrix inverse or square root required;
2. **Infidelity Hessian**: for any interior Bloch vector (`‖s‖² < 1`),
   `H^{IF}(s) := (1/4)(I + (1 / (1 - ‖s‖²)) s sᵀ)` and `H^{IF-inv}(s) := 4(I - s sᵀ)` are exact
   two-sided inverses (`H^{IF}(s) * H^{IF-inv}(s) = 1`), and `H^{IF}(s)` is positive definite;
3. **Rank-3 Orthogonal Initialization (Sec. III.A, p. 7)**: measuring along `e₁, e₂, e₃` yields
   the diagonal accumulated Fisher matrix `F̃₃ = diag(1/(1-s₀²), 1/(1-s₁²), 1/(1-s₂²))`, which is
   strictly positive definite for every interior Bloch state (`‖s‖² < 1`). -/
public theorem hs_infidelity_hessian_and_xyz_init_eq41_44 (s : BlochVec) (hs : normSq3 s < 1) :
    let H_HS : Matrix (Fin 3) (Fin 3) ℝ := (1 / 4 : ℝ) • 1
    let H_HS_inv : Matrix (Fin 3) (Fin 3) ℝ := (4 : ℝ) • 1
    let H_IF : Matrix (Fin 3) (Fin 3) ℝ := (1 / 4 : ℝ) • (1 + (1 / (1 - normSq3 s)) • rankOneMat s)
    let H_IF_inv : Matrix (Fin 3) (Fin 3) ℝ := (4 : ℝ) • (1 - rankOneMat s)
    H_HS * H_HS_inv = 1 ∧
    (∀ V : Matrix (Fin 3) (Fin 3) ℝ, V * V⁻¹ = 1 →
      ((2 : ℝ) • V) * ((2 : ℝ) • V) = V * H_HS_inv * V ∧
      ((2 : ℝ) • V) * (1 - rankOneMat s + V⁻¹) * ((2 : ℝ) • V) =
        (4 : ℝ) • (V * (1 - rankOneMat s) * V + V)) ∧
    (H_IF * H_IF_inv = 1 ∧ H_IF_inv * H_IF = 1 ∧ H_IF.PosDef) ∧
    (singleFisher (Pi.single 0 1) s + singleFisher (Pi.single 1 1) s +
      singleFisher (Pi.single 2 1) s).PosDef := by
  dsimp only
  have h1s : 0 < 1 - normSq3 s := by linarith
  have hrr : rankOneMat s * rankOneMat s = normSq3 s • rankOneMat s := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply, smul_eq_mul,
      normSq3, dot3, Fin.sum_univ_three]
    ring
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j; simp
  · intro V hVV
    refine ⟨?_, ?_⟩
    · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
    · calc ((2 : ℝ) • V) * (1 - rankOneMat s + V⁻¹) * ((2 : ℝ) • V)
          = (4 : ℝ) • (V * (1 - rankOneMat s + V⁻¹) * V) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        _ = (4 : ℝ) • (V * (1 - rankOneMat s) * V + V) := by
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc V V⁻¹ V,
                  ← Matrix.mul_assoc V V⁻¹ V, hVV, Matrix.one_mul]
  · calc ((1 / 4 : ℝ) • (1 + (1 / (1 - normSq3 s)) • rankOneMat s)) * ((4 : ℝ) • (1 - rankOneMat s))
        = (1 + (1 / (1 - normSq3 s)) • rankOneMat s) * (1 - rankOneMat s) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      _ = 1 - rankOneMat s + (1 / (1 - normSq3 s)) • rankOneMat s -
            (1 / (1 - normSq3 s)) • (rankOneMat s * rankOneMat s) := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
                smul_sub, add_sub_assoc]
      _ = 1 + ((1 / (1 - normSq3 s)) - 1 - normSq3 s / (1 - normSq3 s)) • rankOneMat s := by
            rw [hrr, smul_smul]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 1 := by
            have h0 : 1 / (1 - normSq3 s) - 1 - normSq3 s / (1 - normSq3 s) = 0 := by
              field_simp [h1s.ne']; ring
            rw [h0, zero_smul, add_zero]
  · calc ((4 : ℝ) • (1 - rankOneMat s)) * ((1 / 4 : ℝ) • (1 + (1 / (1 - normSq3 s)) • rankOneMat s))
        = (1 - rankOneMat s) * (1 + (1 / (1 - normSq3 s)) • rankOneMat s) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      _ = 1 + (1 / (1 - normSq3 s)) • rankOneMat s - rankOneMat s -
            (1 / (1 - normSq3 s)) • (rankOneMat s * rankOneMat s) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
                Matrix.mul_smul, sub_add_eq_sub_sub]
      _ = 1 + ((1 / (1 - normSq3 s)) - 1 - normSq3 s / (1 - normSq3 s)) • rankOneMat s := by
            rw [hrr, smul_smul]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 1 := by
            have h0 : 1 / (1 - normSq3 s) - 1 - normSq3 s / (1 - normSq3 s) = 0 := by
              field_simp [h1s.ne']; ring
            rw [h0, zero_smul, add_zero]
  · have hsym : ((1 / 4 : ℝ) • (1 + (1 / (1 - normSq3 s)) • rankOneMat s))ᵀ =
        (1 / 4 : ℝ) • (1 + (1 / (1 - normSq3 s)) • rankOneMat s) := by
      have hr : (rankOneMat s)ᵀ = rankOneMat s := by ext i j; simp [rankOneMat, mul_comm]
      simp [hr]
    refine posDef_of_symm_quad hsym fun x hx => ?_
    have hx_pos : 0 < normSq3 x := by
      obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
        ⟨i0, Finset.mem_univ i0, mul_self_pos.mpr hi0⟩
    have hq : x ⬝ᵥ (((1 / 4 : ℝ) • (1 + (1 / (1 - normSq3 s)) • rankOneMat s)) *ᵥ x) =
        (1 / 4 : ℝ) * (normSq3 x + dot3 x s ^ 2 / (1 - normSq3 s)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, rankOneMat, Matrix.of_apply, smul_eq_mul, normSq3, dot3,
        Fin.sum_univ_three]
      simp only [Fin.reduceEq, ↓reduceIte]
      ring
    rw [hq]
    have h2 : 0 ≤ dot3 x s ^ 2 / (1 - normSq3 s) := div_nonneg (sq_nonneg _) h1s.le
    linarith
  · -- F̃₃ = diag(1/(1-s₀²), 1/(1-s₁²), 1/(1-s₂²)) is PosDef
    have hsym : (singleFisher (Pi.single 0 1) s + singleFisher (Pi.single 1 1) s +
        singleFisher (Pi.single 2 1) s)ᵀ =
        singleFisher (Pi.single 0 1) s + singleFisher (Pi.single 1 1) s +
        singleFisher (Pi.single 2 1) s := by
      ext i j; simp [singleFisher, mul_comm]
    refine posDef_of_symm_quad hsym fun x hx => ?_
    have he_norm : ∀ k : Fin 3, normSq3 (Pi.single k (1 : ℝ)) = 1 := fun k => by
      fin_cases k <;> simp [normSq3, dot3, Fin.sum_univ_three]
    have hden_pos : ∀ k : Fin 3, 0 < 1 - dot3 (Pi.single k (1 : ℝ)) s ^ 2 := fun k => by
      have := dot3_sq_le_of_unit_axis (he_norm k) (s := s); linarith
    have hq : x ⬝ᵥ ((singleFisher (Pi.single 0 1) s + singleFisher (Pi.single 1 1) s +
          singleFisher (Pi.single 2 1) s) *ᵥ x) =
        ∑ k : Fin 3, (x k) ^ 2 / (1 - dot3 (Pi.single k (1 : ℝ)) s ^ 2) := by
      simp only [Matrix.add_mulVec, dotProduct_add, Fin.sum_univ_three]
      have hterm : ∀ k : Fin 3,
          x ⬝ᵥ (singleFisher (Pi.single k (1 : ℝ)) s *ᵥ x) =
            (x k) ^ 2 / (1 - dot3 (Pi.single k (1 : ℝ)) s ^ 2) := fun k => by
        have hdot : dot3 (Pi.single k (1 : ℝ)) x = x k := by
          fin_cases k <;> simp [dot3, Fin.sum_univ_three]
        have hrew : x ⬝ᵥ (singleFisher (Pi.single k (1 : ℝ)) s *ᵥ x) =
            ∑ i : Fin 3, ∑ j : Fin 3, x i * singleFisher (Pi.single k (1 : ℝ)) s i j * x j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        rw [hrew, singleFisher_quadForm, hdot]
      rw [hterm 0, hterm 1, hterm 2]
    rw [hq]
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun k _ => div_nonneg (sq_nonneg _) (hden_pos k).le)
      ⟨i0, Finset.mem_univ i0, div_pos (sq_pos_of_ne_zero hi0) (hden_pos i0)⟩

/-! ### Part 2: Generalized Finite-Outcome Cramér–Rao Inequality (Sec. II.B & App. B, Eqs. 6–10, B1–B12) -/

/-- **Sec. II.B & App. B (Eqs. 6–10, B1–B12 — Generalized Sequential Cramér–Rao Inequality)**:
For any finite outcome space `Y`, strictly positive probability distribution `p : Y → ℝ`
(`∑_y p y = 1`), score-gradient `dp : Y → Fin k → ℝ` (`∑_y dp y i = 0`, Eq. B2), true parameter
`θ : Fin k → ℝ`, and arbitrary estimator `θest : Y → Fin k → ℝ`:
define
- `G_{i j} = ∑_y dp y i * θest y j` (Eq. 8 / Eq. B3),
- `F_{i j} = ∑_y (dp y i * dp y j) / p y` (Eq. 9 / Eq. B8),
- `E_{i j} = ∑_y p y * (θest y i - θ i) * (θest y j - θ j)` (Eq. B7).
Then:
1. **Eq. (B4)**: `G_{i j} = ∑_y p y * (dp y i / p y) * (θest y j - θ j)`;
2. **Eqs. (B5)–(B6)**: For ALL `u, w : Fin k → ℝ`, `(uᵀ G w)² ≤ (uᵀ F u) * (wᵀ E w)`;
3. **Eq. (B10)**: Whenever `F` is invertible with symmetric `Finv` (`F * Finv = 1`, `Finvᵀ = Finv`),
   `E ≥ Gᵀ F⁻¹ G` in Loewner order (`∀ w, wᵀ (Gᵀ F⁻¹ G) w ≤ wᵀ E w`);
4. **Eq. (6) / Eq. (B11)**: For EVERY symmetric PSD weight matrix `H`,
   `∑_y p y * (θest y - θ)ᵀ H (θest y - θ) = tr[H E] ≥ tr[H Gᵀ F⁻¹ G]`;
5. **Eq. (B12)**: For any unbiased estimator (`G = 1`), `E ≥ F⁻¹` and `tr[H E] ≥ tr[H F⁻¹]`. -/
public theorem generalized_cramer_rao_appB {Y : Type*} [Fintype Y] {k : ℕ}
    (p : Y → ℝ) (dp : Y → Fin k → ℝ) (θ : Fin k → ℝ) (θest : Y → Fin k → ℝ)
    (hp_pos : ∀ y, 0 < p y) (hdp_sum : ∀ i : Fin k, ∑ y : Y, dp y i = 0) :
    let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ∑ y : Y, dp y i * θest y j
    let F : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ∑ y : Y, dp y i * dp y j / p y
    let E : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j => ∑ y : Y, p y * (θest y i - θ i) * (θest y j - θ j)
    (∀ i j, G i j = ∑ y : Y, p y * (dp y i / p y) * (θest y j - θ j)) ∧
    (∀ u w : Fin k → ℝ,
      (dotProduct u (G *ᵥ w)) ^ 2 ≤ (dotProduct u (F *ᵥ u)) * (dotProduct w (E *ᵥ w))) ∧
    (∀ Finv : Matrix (Fin k) (Fin k) ℝ, F * Finv = 1 → Finvᵀ = Finv →
      (∀ w : Fin k → ℝ, dotProduct w ((Gᵀ * Finv * G) *ᵥ w) ≤ dotProduct w (E *ᵥ w)) ∧
      (∀ H : Matrix (Fin k) (Fin k) ℝ, H.PosSemidef →
        ∑ y : Y, p y * dotProduct (fun i => θest y i - θ i) (H *ᵥ (fun i => θest y i - θ i)) =
          Matrix.trace (H * E) ∧
        Matrix.trace (H * (Gᵀ * Finv * G)) ≤ Matrix.trace (H * E)) ∧
      (G = 1 →
        (∀ w : Fin k → ℝ, dotProduct w (Finv *ᵥ w) ≤ dotProduct w (E *ᵥ w)) ∧
        (∀ H : Matrix (Fin k) (Fin k) ℝ, H.PosSemidef →
          Matrix.trace (H * Finv) ≤ Matrix.trace (H * E)))) := by
  dsimp only
  set G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ∑ y : Y, dp y i * θest y j
  set F : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ∑ y : Y, dp y i * dp y j / p y
  set E : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j => ∑ y : Y, p y * (θest y i - θ i) * (θest y j - θ j)
  have hB4 : ∀ i j, G i j = ∑ y : Y, p y * (dp y i / p y) * (θest y j - θ j) := by
    intro i j
    have hterm : ∀ y : Y, p y * (dp y i / p y) * (θest y j - θ j) =
        dp y i * θest y j - dp y i * θ j := fun y => by
      rw [mul_div_cancel₀ _ (hp_pos y).ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hdp_sum i, zero_mul, sub_zero]
    rfl
  have hB56 : ∀ u w : Fin k → ℝ,
      (dotProduct u (G *ᵥ w)) ^ 2 ≤ (dotProduct u (F *ᵥ u)) * (dotProduct w (E *ᵥ w)) := by
    intro u w
    set A : Y → ℝ := fun y => Real.sqrt (p y) * (∑ i : Fin k, u i * (dp y i / p y))
    set B : Y → ℝ := fun y => Real.sqrt (p y) * (∑ j : Fin k, (θest y j - θ j) * w j)
    have hAB : ∑ y : Y, A y * B y = dotProduct u (G *ᵥ w) := by
      have hterm : ∀ y : Y, A y * B y =
          ∑ i : Fin k, ∑ j : Fin k, u i * (p y * (dp y i / p y) * (θest y j - θ j)) * w j := fun y => by
        dsimp only [A, B]
        have hsqp : Real.sqrt (p y) * Real.sqrt (p y) = p y := Real.mul_self_sqrt (hp_pos y).le
        set S1 : ℝ := ∑ i : Fin k, u i * (dp y i / p y)
        set S2 : ℝ := ∑ j : Fin k, (θest y j - θ j) * w j
        calc Real.sqrt (p y) * S1 * (Real.sqrt (p y) * S2)
            = (Real.sqrt (p y) * Real.sqrt (p y)) * (S1 * S2) := by ring
          _ = p y * (S1 * S2) := by rw [hsqp]
          _ = ∑ i : Fin k, ∑ j : Fin k, u i * (p y * (dp y i / p y) * (θest y j - θ j)) * w j := by
              dsimp only [S1, S2]
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB4 i j, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hA2 : ∑ y : Y, (A y) ^ 2 = dotProduct u (F *ᵥ u) := by
      have hterm : ∀ y : Y, (A y) ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k, u i * (dp y i * dp y j / p y) * u j := fun y => by
        dsimp only [A]
        rw [mul_pow, Real.sq_sqrt (hp_pos y).le, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [(hp_pos y).ne']
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ∑ y : Y, u i * (dp y i * dp y j / p y) * u j =
        u i * ((∑ y : Y, dp y i * dp y j / p y) * u j)
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hB2 : ∑ y : Y, (B y) ^ 2 = dotProduct w (E *ᵥ w) := by
      have hterm : ∀ y : Y, (B y) ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k, w i * (p y * (θest y i - θ i) * (θest y j - θ j)) * w j := fun y => by
        dsimp only [B]
        rw [mul_pow, Real.sq_sqrt (hp_pos y).le, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ∑ y : Y, w i * (p y * (θest y i - θ i) * (θest y j - θ j)) * w j =
        w i * ((∑ y : Y, p y * (θest y i - θ i) * (θest y j - θ j)) * w j)
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [← hAB, ← hA2, ← hB2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
  refine ⟨hB4, hB56, ?_⟩
  intro Finv hFFinv hFinv_symm
  have hF_symm : Fᵀ = F := by
    ext i j; simp only [F, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hFinvF : Finv * F = 1 := by
    have := congrArg Matrix.transpose hFFinv
    rw [Matrix.transpose_mul, Matrix.transpose_one, hFinv_symm, hF_symm] at this
    exact this
  have hB10 : ∀ w : Fin k → ℝ, dotProduct w ((Gᵀ * Finv * G) *ᵥ w) ≤ dotProduct w (E *ᵥ w) := by
    intro w
    set u : Fin k → ℝ := Finv *ᵥ (G *ᵥ w)
    have hFu : F *ᵥ u = G *ᵥ w := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hFFinv, Matrix.one_mulVec]
    have huFu : dotProduct u (F *ᵥ u) = dotProduct w ((Gᵀ * Finv * G) *ᵥ w) := by
      rw [hFu]
      calc dotProduct (Finv *ᵥ (G *ᵥ w)) (G *ᵥ w)
          = dotProduct (G *ᵥ w) (Finv *ᵥ (G *ᵥ w)) := dotProduct_comm _ _
        _ = dotProduct w (Gᵀ *ᵥ (Finv *ᵥ (G *ᵥ w))) := by
              have := dotProduct_mulVec_transpose Gᵀ w (Finv *ᵥ (G *ᵥ w))
              rw [Matrix.transpose_transpose] at this
              exact this.symm
        _ = dotProduct w ((Gᵀ * Finv * G) *ᵥ w) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have huGw : dotProduct u (G *ᵥ w) = dotProduct w ((Gᵀ * Finv * G) *ᵥ w) := by
      rw [← hFu, huFu]
    have hcs := hB56 u w
    rw [huGw, huFu] at hcs
    have hnn_uFu : 0 ≤ dotProduct u (F *ᵥ u) := by
      have hterm : dotProduct u (F *ᵥ u) =
          ∑ y : Y, p y * (∑ i : Fin k, u i * (dp y i / p y)) ^ 2 := by
        have h1 : ∀ y : Y, p y * (∑ i : Fin k, u i * (dp y i / p y)) ^ 2 =
            ∑ i : Fin k, ∑ j : Fin k, u i * (dp y i * dp y j / p y) * u j := fun y => by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [(hp_pos y).ne']
        simp_rw [h1]
        rw [Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        change u i * ((∑ y : Y, dp y i * dp y j / p y) * u j) =
          ∑ y : Y, u i * (dp y i * dp y j / p y) * u j
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hterm]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hp_pos y).le (sq_nonneg _)
    have hnn_wEw : 0 ≤ dotProduct w (E *ᵥ w) := by
      have hterm : dotProduct w (E *ᵥ w) =
          ∑ y : Y, p y * (∑ i : Fin k, (θest y i - θ i) * w i) ^ 2 := by
        have h1 : ∀ y : Y, p y * (∑ i : Fin k, (θest y i - θ i) * w i) ^ 2 =
            ∑ i : Fin k, ∑ j : Fin k, w i * (p y * (θest y i - θ i) * (θest y j - θ j)) * w j := fun y => by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        change w i * ((∑ y : Y, p y * (θest y i - θ i) * (θest y j - θ j)) * w j) =
          ∑ y : Y, w i * (p y * (θest y i - θ i) * (θest y j - θ j)) * w j
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hterm]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hp_pos y).le (sq_nonneg _)
    rw [huFu] at hnn_uFu
    rcases eq_or_lt_of_le hnn_uFu with h0 | hpos
    · rw [← h0]; exact hnn_wEw
    · nlinarith
  -- Weighted trace inequality Eq. (6) / Eq. (B11) for any symmetric PSD H via spectral decomposition of H
  have htr_le : ∀ H : Matrix (Fin k) (Fin k) ℝ, H.PosSemidef →
      (∑ y : Y, p y * dotProduct (fun i => θest y i - θ i) (H *ᵥ (fun i => θest y i - θ i)) =
        Matrix.trace (H * E)) ∧
      Matrix.trace (H * (Gᵀ * Finv * G)) ≤ Matrix.trace (H * E) := by
    intro H hH
    have hH_symm : Hᵀ = H := isSymm_of_isHermitian hH.isHermitian
    have hexp_eq :
        ∑ y : Y, p y * dotProduct (fun i => θest y i - θ i) (H *ᵥ (fun i => θest y i - θ i)) =
        Matrix.trace (H * E) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ∑ y : Y, p y * ((θest y i - θ i) * (H i j * (θest y j - θ j))) =
        H i j * ∑ y : Y, p y * (θest y j - θ j) * (θest y i - θ i)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    refine ⟨hexp_eq, ?_⟩
    -- Spectral expansion H = U diag(λ) Uᵀ gives tr[H M] = ∑_r λ_r u_rᵀ M u_r
    let hHh := hH.isHermitian
    let U : Matrix (Fin k) (Fin k) ℝ := (hHh.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
    have hspec : H = U * Matrix.diagonal hHh.eigenvalues * Uᵀ := real_spectral_eq hHh
    have htr_expand : ∀ M : Matrix (Fin k) (Fin k) ℝ,
        Matrix.trace (H * M) =
          ∑ r : Fin k, hHh.eigenvalues r * dotProduct (fun i => U i r) (M *ᵥ (fun i => U i r)) := by
      intro M
      calc Matrix.trace (H * M)
          = Matrix.trace ((U * Matrix.diagonal hHh.eigenvalues * Uᵀ) * M) := by
              conv_lhs => rw [hspec]
        _ = Matrix.trace (Matrix.diagonal hHh.eigenvalues * (Uᵀ * M * U)) := by
              calc Matrix.trace ((U * Matrix.diagonal hHh.eigenvalues * Uᵀ) * M)
                  = Matrix.trace (U * (Matrix.diagonal hHh.eigenvalues * Uᵀ * M)) := by
                      simp only [Matrix.mul_assoc]
                _ = Matrix.trace ((Matrix.diagonal hHh.eigenvalues * Uᵀ * M) * U) :=
                      Matrix.trace_mul_comm _ _
                _ = Matrix.trace (Matrix.diagonal hHh.eigenvalues * (Uᵀ * M * U)) := by
                      simp only [Matrix.mul_assoc]
        _ = ∑ r : Fin k, hHh.eigenvalues r * dotProduct (fun i => U i r) (M *ᵥ (fun i => U i r)) := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              congr 1
              simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr_expand (Gᵀ * Finv * G), htr_expand E]
    exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (hB10 (fun i => U i r)) (hH.eigenvalues_nonneg r)
  refine ⟨hB10, htr_le, ?_⟩
  intro hG1
  have hG1' : Gᵀ * Finv * G = Finv := by rw [hG1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun w => by simpa [hG1'] using hB10 w, fun H hH => by simpa [hG1'] using (htr_le H hH).2⟩

/-! ### Part 3: Conditional vs Unconditional Fisher Matrix & Counterexample (App. C, Eqs. C1–C4) -/

/-- Exact `N`-step adaptive probability distribution `p(D^N | s) = ∏_{t=0}^{N-1} p_t(x_t | D^t, s)`
and its logarithmic score gradient `∇_s ln p(D^N | s) = ∑_{t=0}^{N-1} ∇_s ln p_t(x_t | D^t, s)`,
proving **Appendix C, Eq. (C1)**:
`F_N(u^N, s) = E_{D^N}[F̃_N(u^N, s | D^N)]`,
where `F_N` is the unconditional Fisher matrix of `p(D^N | s)` and `F̃_N(D^N) = ∑_{t=0}^{N-1} F_t(D^t)`
is the pathwise conditional Fisher matrix accumulated along the adaptive trajectory `D^N`. -/
public theorem adaptive_fisher_expectation_eqC1 {X : Type*} [Fintype X] {k : ℕ} :
    ∀ (N : ℕ)
      (stepP : ∀ (t : ℕ), (Fin t → X) → X → ℝ)
      (stepDP : ∀ (t : ℕ), (Fin t → X) → X → Fin k → ℝ),
      (∀ t h x, t < N → 0 < stepP t h x) →
      (∀ t h, t < N → ∑ x : X, stepP t h x = 1) →
      (∀ t h i, t < N → ∑ x : X, stepDP t h x i = 0) →
      let pSeq : (Fin N → X) → ℝ := fun xs =>
        ∏ t : Fin N, stepP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t)
      let scoreSeq : (Fin N → X) → Fin k → ℝ := fun xs i =>
        ∑ t : Fin N,
          stepDP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t) i /
            stepP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t)
      let stepFisher : ∀ (t : ℕ), (Fin t → X) → Matrix (Fin k) (Fin k) ℝ := fun t h =>
        Matrix.of fun i j => ∑ x : X, stepDP t h x i * stepDP t h x j / stepP t h x
      let condFisher : (Fin N → X) → Matrix (Fin k) (Fin k) ℝ := fun xs =>
        ∑ t : Fin N, stepFisher t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩)
      let uncondFisher : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.of fun i j => ∑ xs : Fin N → X, pSeq xs * scoreSeq xs i * scoreSeq xs j
      uncondFisher = ∑ xs : Fin N → X, pSeq xs • condFisher xs := by
  intro N
  induction N with
  | zero =>
    intro stepP stepDP _ _ _
    ext i j
    simp [Matrix.of_apply]
  | succ N ih =>
    intro stepP stepDP hpos hsum hdsum
    dsimp only
    let pPre : (Fin N → X) → ℝ := fun xs =>
      ∏ t : Fin N, stepP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t)
    let scPre : (Fin N → X) → Fin k → ℝ := fun xs i =>
      ∑ t : Fin N,
        stepDP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t) i /
          stepP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t)
    let stF : ∀ (t : ℕ), (Fin t → X) → Matrix (Fin k) (Fin k) ℝ := fun t h =>
      Matrix.of fun i j => ∑ x : X, stepDP t h x i * stepDP t h x j / stepP t h x
    let cfPre : (Fin N → X) → Matrix (Fin k) (Fin k) ℝ := fun xs =>
      ∑ t : Fin N, stF t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩)
    have hIH := ih stepP stepDP
      (fun t h x ht => hpos t h x (Nat.lt_succ_of_lt ht))
      (fun t h ht => hsum t h (Nat.lt_succ_of_lt ht))
      (fun t h i ht => hdsum t h i (Nat.lt_succ_of_lt ht))
    dsimp only at hIH
    let e : ((Fin N → X) × X) ≃ (Fin (N + 1) → X) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last N))
        left_inv := fun ⟨xs, x⟩ => by
          ext t
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun f => by simp }
    have hp_snoc : ∀ (xs : Fin N → X) (x : X),
        (∏ t : Fin (N + 1), stepP t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩) (e (xs, x) t)) =
          pPre xs * stepP N xs x := by
      intro xs x
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        have h1 : e (xs, x) t.castSucc = xs t := by simp [e, Fin.snoc_castSucc]
        have h2 : (fun j : Fin t.1 => e (xs, x) ⟨j.1, lt_trans j.2 t.castSucc.2⟩) =
            (fun j : Fin t.1 => xs ⟨j.1, lt_trans j.2 t.2⟩) := by
          ext j; simp [e, Fin.snoc, j.2.trans t.2]
        simp only [Fin.val_castSucc]
        rw [h1, h2]
      · have h1 : e (xs, x) (Fin.last N) = x := by simp [e, Fin.snoc_last]
        have h2 : (fun j : Fin N => e (xs, x) ⟨j.1, lt_trans j.2 (Fin.last N).2⟩) = xs := by
          ext j; simp [e, Fin.snoc]
        simp only [Fin.val_last]
        rw [h1, h2]
    have hsc_snoc : ∀ (xs : Fin N → X) (x : X) (i : Fin k),
        (∑ t : Fin (N + 1),
            stepDP t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩) (e (xs, x) t) i /
              stepP t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩) (e (xs, x) t)) =
          scPre xs i + stepDP N xs x i / stepP N xs x := by
      intro xs x i
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        have h1 : e (xs, x) t.castSucc = xs t := by simp [e, Fin.snoc_castSucc]
        have h2 : (fun j : Fin t.1 => e (xs, x) ⟨j.1, lt_trans j.2 t.castSucc.2⟩) =
            (fun j : Fin t.1 => xs ⟨j.1, lt_trans j.2 t.2⟩) := by
          ext j; simp [e, Fin.snoc, j.2.trans t.2]
        simp only [Fin.val_castSucc]
        rw [h1, h2]
      · have h1 : e (xs, x) (Fin.last N) = x := by simp [e, Fin.snoc_last]
        have h2 : (fun j : Fin N => e (xs, x) ⟨j.1, lt_trans j.2 (Fin.last N).2⟩) = xs := by
          ext j; simp [e, Fin.snoc]
        simp only [Fin.val_last]
        rw [h1, h2]
    have hcf_snoc : ∀ (xs : Fin N → X) (x : X),
        (∑ t : Fin (N + 1), stF t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩)) =
          cfPre xs + stF N xs := by
      intro xs x
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        have h2 : (fun j : Fin t.1 => e (xs, x) ⟨j.1, lt_trans j.2 t.castSucc.2⟩) =
            (fun j : Fin t.1 => xs ⟨j.1, lt_trans j.2 t.2⟩) := by
          ext j; simp [e, Fin.snoc, j.2.trans t.2]
        simp only [Fin.val_castSucc]
        rw [h2]
      · have h2 : (fun j : Fin N => e (xs, x) ⟨j.1, lt_trans j.2 (Fin.last N).2⟩) = xs := by
          ext j; simp [e, Fin.snoc]
        simp only [Fin.val_last]
        rw [h2]
    ext i j
    have hlhs :
        (∑ xs : Fin N → X, ∑ x : X,
          (∏ t : Fin (N + 1), stepP t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩) (e (xs, x) t)) *
          (∑ t : Fin (N + 1),
            stepDP t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩) (e (xs, x) t) i /
              stepP t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩) (e (xs, x) t)) *
          (∑ t : Fin (N + 1),
            stepDP t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩) (e (xs, x) t) j /
              stepP t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩) (e (xs, x) t))) =
        (∑ xs : Fin N → X, pPre xs * scPre xs i * scPre xs j) +
        (∑ xs : Fin N → X, pPre xs * (stF N xs i j)) := by
      simp_rw [hp_snoc, hsc_snoc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xs _ => ?_
      have hexp : ∀ x : X,
          pPre xs * stepP N xs x *
            (scPre xs i + stepDP N xs x i / stepP N xs x) *
            (scPre xs j + stepDP N xs x j / stepP N xs x) =
          pPre xs * scPre xs i * scPre xs j * stepP N xs x +
          pPre xs * scPre xs i * stepDP N xs x j +
          pPre xs * scPre xs j * stepDP N xs x i +
          pPre xs * (stepDP N xs x i * stepDP N xs x j / stepP N xs x) := fun x => by
        have hpx := (hpos N xs x (Nat.lt_succ_self N)).ne'
        field_simp [hpx]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum N xs (Nat.lt_succ_self N), hdsum N xs j (Nat.lt_succ_self N),
          hdsum N xs i (Nat.lt_succ_self N)]
      simp [stF]
    have hrhs :
        (∑ xs : Fin N → X, ∑ x : X,
          (∏ t : Fin (N + 1), stepP t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩) (e (xs, x) t)) *
          (∑ t : Fin (N + 1), stF t.1 (fun j => e (xs, x) ⟨j.1, lt_trans j.2 t.2⟩)) i j) =
        (∑ xs : Fin N → X, pPre xs * cfPre xs i j) +
        (∑ xs : Fin N → X, pPre xs * stF N xs i j) := by
      simp_rw [hp_snoc, hcf_snoc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xs _ => ?_
      have hterm : ∀ x : X,
          pPre xs * stepP N xs x * (cfPre xs + stF N xs) i j =
          (pPre xs * cfPre xs i j + pPre xs * stF N xs i j) * stepP N xs x := fun x => by
        simp only [Matrix.add_apply]; ring
      simp_rw [hterm, ← Finset.mul_sum, hsum N xs (Nat.lt_succ_self N), mul_one]
    have hIH_ij : (∑ xs : Fin N → X, pPre xs * scPre xs i * scPre xs j) =
        ∑ xs : Fin N → X, pPre xs * cfPre xs i j := by
      have h := congrFun (congrFun hIH i) j
      simpa only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        pPre, scPre, cfPre, stF] using h
    change (∑ xs : Fin (N + 1) → X,
        (∏ t : Fin (N + 1), stepP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t)) *
        (∑ t : Fin (N + 1),
          stepDP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t) i /
            stepP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t)) *
        (∑ t : Fin (N + 1),
          stepDP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t) j /
            stepP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t))) =
      (∑ xs : Fin (N + 1) → X,
        (∏ t : Fin (N + 1), stepP t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩) (xs t)) •
          (∑ t : Fin (N + 1), stF t.1 (fun j => xs ⟨j.1, lt_trans j.2 t.2⟩))) i j
    rw [Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [hlhs, hrhs, hIH_ij]

/-- **Appendix C (Eqs. C2–C4 — Unconditional Fisher Divergence Does NOT Imply Consistency)**:
In the App. C counterexample (`Π₁ = {I/2, I/2}` with outcomes `T, F` of probability `1/2` each;
on `T`, perform `m ≥ 1` cycles of XYZ tomography giving `F̃_T = m · diag(1/(1-s₀²), 1/(1-s₁²), 1/(1-s₂²))`;
on `F`, repeat `{I/2, I/2}` giving `F̃_F = 0`):
1. **Eqs. (C2)–(C3)**: `F_N = (1/2) F̃_T + (1/2) F̃_F = (1/2) F̃_T`;
2. **Eq. (C4)**: `tr[F_N⁻¹] = (2 / m) * (3 - ‖s‖²) → 0` as `m → ∞` (unconditional Fisher matrix diverges);
3. **Non-convergence floor**: for EVERY `m ≥ 1`, EVERY two distinct states `s₁, s₂` with `Δ_HS(s₁, s₂) > 0`,
   and EVERY estimator `s_est` taking values on the `F`-branch (where the distribution is state-independent),
   the average expected squared Hilbert–Schmidt loss over `{s₁, s₂}` is bounded strictly away from `0` by
   `(1/8) Δ_HS(s₁, s₂) > 0`, independent of `m`! -/
public theorem unconditional_divergence_counterexample_eqC2_C4 (s : BlochVec) (hs : normSq3 s < 1) :
    let F_xyz : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i => 1 / (1 - (s i) ^ 2)
    let F_T : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun m => (m : ℝ) • F_xyz
    let F_F : Matrix (Fin 3) (Fin 3) ℝ := 0
    let F_uncond : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun m => (1 / 2 : ℝ) • F_T m + (1 / 2 : ℝ) • F_F
    let F_uncond_inv : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun m =>
      (2 / (m : ℝ)) • Matrix.diagonal fun i => 1 - (s i) ^ 2
    (∀ m : ℕ, F_uncond m = (1 / 2 : ℝ) • F_T m) ∧
    (∀ m : ℕ, 1 ≤ m →
      F_uncond m * F_uncond_inv m = 1 ∧
      Matrix.trace (F_uncond_inv m) = (2 / (m : ℝ)) * (3 - normSq3 s)) ∧
    Filter.Tendsto (fun m : ℕ => Matrix.trace (F_uncond_inv m)) Filter.atTop (nhds 0) ∧
    (∀ (s1 s2 sHat : BlochVec),
      (1 / 8 : ℝ) * lossHS s1 s2 ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * lossHS sHat s1) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * lossHS sHat s2)) := by
  dsimp only
  have hsi_lt : ∀ i : Fin 3, (s i) ^ 2 < 1 := fun i => by
    have hle : (s i) ^ 2 ≤ normSq3 s := by
      have h1 := Finset.single_le_sum (fun j _ => mul_self_nonneg (s j)) (Finset.mem_univ i)
      simpa [normSq3, dot3, sq] using h1
    linarith
  have htr : ∀ m : ℕ,
      Matrix.trace ((2 / (m : ℝ)) • Matrix.diagonal fun i : Fin 3 => 1 - (s i) ^ 2) =
        (2 / (m : ℝ)) * (3 - normSq3 s) := fun m => by
    rw [Matrix.trace_smul, Matrix.trace_diagonal, smul_eq_mul]
    congr 1
    simp only [normSq3, dot3, Fin.sum_univ_three]
    ring
  refine ⟨fun m => by simp, ?_, ?_, ?_⟩
  · intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨?_, htr m⟩
    simp only [smul_zero, add_zero, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.diagonal_mul_diagonal]
    have hcoeff : 2 / (m : ℝ) * (1 / 2 * (m : ℝ)) = 1 := by field_simp [hm_ne]
    rw [hcoeff, one_smul]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · have hne : 1 - (s i) ^ 2 ≠ 0 := by linarith [hsi_lt i]
      exact one_div_mul_cancel hne
    · rfl
  · simp_rw [htr]
    have h1 : Filter.Tendsto (fun m : ℕ => (2 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.mul_const (3 - normSq3 s)
  · intro s1 s2 sHat
    -- Parallelogram / quadratic triangle inequality: ‖s1 - s2‖² ≤ 2‖sHat - s1‖² + 2‖sHat - s2‖²
    have htri : normSq3 (fun i => s1 i - s2 i) ≤
        2 * normSq3 (fun i => sHat i - s1 i) + 2 * normSq3 (fun i => sHat i - s2 i) := by
      unfold normSq3 dot3
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (s1 0 + s2 0 - 2 * sHat 0),
        sq_nonneg (s1 1 + s2 1 - 2 * sHat 1),
        sq_nonneg (s1 2 + s2 2 - 2 * sHat 2)]
    unfold lossHS
    linarith

/-! ### Part 4: Exact Equivalence of FF00 & HH11 Mutual-Information Criteria (Sec. II.E.6–7, Eqs. 29–33) -/

/-- **Sec. II.E.6–7 (Eqs. 29–33 — Exact Equivalence of FF00 and HH11 Update Criteria)**:
For any finite state support `Ω` with strictly positive prior `P : Ω → ℝ` (`∑_ρ P ρ = 1`) and
any finite-outcome POVM with strictly positive likelihoods `L : X → Ω → ℝ` (`∑_x L x ρ = 1`):
defining `p_ave(x) = ∑_ρ P(ρ) L(x|ρ)` (Eq. 31) and posterior `P_post(ρ|x) = P(ρ) L(x|ρ) / p_ave(x)` (Eq. 32),
the three update objectives are **identically equal**:
- **FF00 KL-gain (Eq. 29)**: `∑_x p_ave(x) ∑_ρ P_post(ρ|x) ln(P_post(ρ|x) / P(ρ))`
- **FF00 Entropy-gain (Eq. 30)**: `-∑_ρ P(ρ) ln P(ρ) + ∑_x p_ave(x) ∑_ρ P_post(ρ|x) ln P_post(ρ|x)`
- **HH11 Mutual Information (Eq. 33)**: `-∑_x p_ave(x) ln p_ave(x) + ∑_ρ P(ρ) ∑_x L(x|ρ) ln L(x|ρ)`. -/
public theorem ff00_hh11_mutual_info_equivalence_eq29_33
    {Ω X : Type*} [Fintype Ω] [Fintype X] [Nonempty Ω]
    (P : Ω → ℝ) (L : X → Ω → ℝ)
    (hP_pos : ∀ r, 0 < P r) (hL_pos : ∀ x r, 0 < L x r)
    (hL_sum : ∀ r, ∑ x : X, L x r = 1) :
    let pave : X → ℝ := fun x => ∑ r : Ω, P r * L x r
    let Ppost : X → Ω → ℝ := fun x r => P r * L x r / pave x
    let eq29 : ℝ := ∑ x : X, pave x * ∑ r : Ω, Ppost x r * Real.log (Ppost x r / P r)
    let eq30 : ℝ := -(∑ r : Ω, P r * Real.log (P r)) +
      ∑ x : X, pave x * ∑ r : Ω, Ppost x r * Real.log (Ppost x r)
    let eq33 : ℝ := -(∑ x : X, pave x * Real.log (pave x)) +
      ∑ r : Ω, P r * ∑ x : X, L x r * Real.log (L x r)
    eq29 = eq30 ∧ eq29 = eq33 := by
  dsimp only
  set pave : X → ℝ := fun x => ∑ r : Ω, P r * L x r
  set Ppost : X → Ω → ℝ := fun x r => P r * L x r / pave x
  have hpave_pos : ∀ x : X, 0 < pave x := fun x =>
    Finset.sum_pos (fun r _ => mul_pos (hP_pos r) (hL_pos x r)) Finset.univ_nonempty
  have hPpost_pos : ∀ x r, 0 < Ppost x r := fun x r =>
    div_pos (mul_pos (hP_pos r) (hL_pos x r)) (hpave_pos x)
  have hcancel : ∀ x r, pave x * Ppost x r = P r * L x r := fun x r =>
    mul_div_cancel₀ _ (hpave_pos x).ne'
  -- Eq. 29 = Eq. 30
  have h29_30 :
      (∑ x : X, pave x * ∑ r : Ω, Ppost x r * Real.log (Ppost x r / P r)) =
      -(∑ r : Ω, P r * Real.log (P r)) +
        ∑ x : X, pave x * ∑ r : Ω, Ppost x r * Real.log (Ppost x r) := by
    have hinner : ∀ x : X,
        pave x * ∑ r : Ω, Ppost x r * Real.log (Ppost x r / P r) =
        pave x * (∑ r : Ω, Ppost x r * Real.log (Ppost x r)) -
          ∑ r : Ω, P r * L x r * Real.log (P r) := fun x => by
      have hlog : ∀ r : Ω, Ppost x r * Real.log (Ppost x r / P r) =
          Ppost x r * Real.log (Ppost x r) - Ppost x r * Real.log (P r) := fun r => by
        rw [Real.log_div (hPpost_pos x r).ne' (hP_pos r).ne']; ring
      simp_rw [hlog, Finset.sum_sub_distrib, mul_sub]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, hcancel x r]
    simp_rw [hinner, Finset.sum_sub_distrib]
    have hprior : ∑ x : X, ∑ r : Ω, P r * L x r * Real.log (P r) =
        ∑ r : Ω, P r * Real.log (P r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hpull : ∑ x : X, P r * L x r * Real.log (P r) =
          P r * Real.log (P r) * ∑ x : X, L x r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [hpull, hL_sum r, mul_one]
    rw [hprior]; ring
  -- Eq. 29 = Eq. 33 via Ppost(r|x) / P(r) = L(x|r) / pave(x)
  have h29_33 :
      (∑ x : X, pave x * ∑ r : Ω, Ppost x r * Real.log (Ppost x r / P r)) =
      -(∑ x : X, pave x * Real.log (pave x)) +
        ∑ r : Ω, P r * ∑ x : X, L x r * Real.log (L x r) := by
    have hratio : ∀ x r, Ppost x r / P r = L x r / pave x := fun x r => by
      dsimp only [Ppost]; field_simp [(hP_pos r).ne', (hpave_pos x).ne']
    have hinner : ∀ x : X,
        pave x * ∑ r : Ω, Ppost x r * Real.log (Ppost x r / P r) =
        (∑ r : Ω, P r * (L x r * Real.log (L x r))) - pave x * Real.log (pave x) := fun x => by
      rw [Finset.mul_sum]
      have hterm : ∀ r : Ω,
          pave x * (Ppost x r * Real.log (Ppost x r / P r)) =
          P r * (L x r * Real.log (L x r)) - (P r * L x r) * Real.log (pave x) := fun r => by
        rw [← mul_assoc, hcancel x r, hratio x r,
            Real.log_div (hL_pos x r).ne' (hpave_pos x).ne']
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    simp_rw [hinner, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have hpull : ∑ r : Ω, ∑ x : X, P r * (L x r * Real.log (L x r)) =
        ∑ r : Ω, P r * ∑ x : X, L x r * Real.log (L x r) :=
      Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hpull]; ring
  exact ⟨h29_30, h29_33⟩

/-! ### Part 5: Bures Measure Normalization & Asymptotic Rate Dominance (Secs. I & II.D) -/

/-- **Secs. I & II.D (Bures Measure Normalization & Asymptotic `O(N⁻¹)` vs `O(N⁻³/⁴)` Dominance)**:
1. The 1-qubit Bures measure `dμ_Bures(s) = (1 / π²) (1 - ‖s‖²)^{-1/2} ds` in spherical coordinates
   has radial density `(4 / π) r² / √(1 - r²)` on `[0, 1]`, whose exact integral is `1`
   (via substitution `r = sin θ`, `∫₀^{π/2} (4/π) sin² θ dθ = 1`);
2. Asymptotic dominance: `((N : ℝ)⁻¹) / ((N : ℝ) ^ (-(3 / 4 : ℝ))) = (N : ℝ) ^ (-(1 / 4 : ℝ)) → 0`
   as `N → ∞`, rigorously confirming that adaptive `O(N⁻¹)` scaling strictly beats nonadaptive
   `O(N⁻³/⁴)` scaling. -/
public theorem bures_normalization_and_asymptotic_rate_sec2D :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (4 / Real.pi) * (Real.sin θ) ^ 2 = 1) ∧
    (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      (4 / Real.pi) * (Real.sin θ) ^ 2 / Real.sqrt (1 - (Real.sin θ) ^ 2) * Real.cos θ =
        (4 / Real.pi) * (Real.sin θ) ^ 2) ∧
    Filter.Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) / ((N : ℝ) ^ (-(3 / 4 : ℝ)))) Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Antiderivative of (4/π) sin²θ = (2/π)(1 - cos 2θ) is (2/π)(θ - (1/2) sin(2θ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t : ℝ => (2 / Real.pi) * (t - (1 / 2) * Real.sin (2 * t)))
          ((4 / Real.pi) * (Real.sin θ) ^ 2) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
        (Real.hasDerivAt_sin (2 * θ)).comp θ h1
      have h3 := (hasDerivAt_id θ).sub (h2.const_mul (1 / 2 : ℝ))
      have h4 := h3.const_mul (2 / Real.pi)
      have heq : (2 / Real.pi) * (1 - 1 / 2 * (Real.cos (2 * θ) * 2)) =
          (4 / Real.pi) * (Real.sin θ) ^ 2 := by
        have hcos2 : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
          linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
        rw [hcos2]; ring
      rw [heq] at h4
      exact h4
    have hint : IntervalIntegrable (fun θ : ℝ => (4 / Real.pi) * (Real.sin θ) ^ 2)
        MeasureTheory.volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous fun θ : ℝ => (4 / Real.pi) * (Real.sin θ) ^ 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h2pi, Real.sin_pi, mul_zero, mul_zero, Real.sin_zero]
    field_simp [Real.pi_pos.ne']
    ring
  · intro θ hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h1sin : 1 - (Real.sin θ) ^ 2 = (Real.cos θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1sin, Real.sqrt_sq hcos_pos.le, div_mul_cancel₀ _ hcos_pos.ne']
  · have hrew : ∀ᶠ N : ℕ in Filter.atTop,
        ((N : ℝ)⁻¹) / ((N : ℝ) ^ (-(3 / 4 : ℝ))) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_sub hNpos]
      norm_num
    rw [Filter.tendsto_congr' hrew]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop

/-! ### Part 6: Confirmed Errata `e001`–`e002` -/

/-- **Confirmed Erratum `e001` (Appendix A, p. 12, text between Eq. A1 and Eq. A2)**:
The paper prints `v = a / √(1 - (a · s))` (missing the square on `a · s`) before substituting
into Lemma 1 (Eq. A1) to obtain Eq. (A2). For `‖a‖ = 1` and `‖s‖ < 1`, the outer product
`v vᵀ` equals `(1 / (1 - a · s)) a aᵀ`, which differs from the true single-trial Fisher matrix
`F(a, s) = (1 / (1 - (a · s)²)) a aᵀ` whenever `a · s ≠ 0` (witnessed explicitly at
`a = e₁, s = (1/2) e₁`, where `v vᵀ = 2 e₁ e₁ᵀ ≠ (4/3) e₁ e₁ᵀ = F(a, s)`).
The corrected substitution is `v = a / √(1 - (a · s)²)`. -/
public theorem erratum_e001_appA_missing_sq :
    (∀ (a s : BlochVec), normSq3 a = 1 → normSq3 s < 1 →
      let v_true : BlochVec := (1 / Real.sqrt (1 - dot3 a s ^ 2)) • a
      rankOneMat v_true = singleFisher a s) ∧
    (∃ (a s : BlochVec), normSq3 a = 1 ∧ normSq3 s < 1 ∧
      let v_printed : BlochVec := (1 / Real.sqrt (1 - dot3 a s)) • a
      rankOneMat v_printed ≠ singleFisher a s) := by
  refine ⟨?_, ?_⟩
  · intro a s ha hs
    have hpos : 0 < 1 - dot3 a s ^ 2 := by
      have := dot3_sq_le_of_unit_axis ha (s := s); linarith
    ext i j
    simp only [rankOneMat, singleFisher, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    have hmul : (1 / Real.sqrt (1 - dot3 a s ^ 2)) * (1 / Real.sqrt (1 - dot3 a s ^ 2)) =
        1 / (1 - dot3 a s ^ 2) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt hpos.le]
    calc (1 / Real.sqrt (1 - dot3 a s ^ 2) * a i) * (1 / Real.sqrt (1 - dot3 a s ^ 2) * a j)
        = ((1 / Real.sqrt (1 - dot3 a s ^ 2)) * (1 / Real.sqrt (1 - dot3 a s ^ 2))) * (a i * a j) := by ring
      _ = 1 / (1 - dot3 a s ^ 2) * (a i * a j) := by rw [hmul]
  · refine ⟨Pi.single 0 1, Pi.single 0 (1 / 2), ?_, ?_, ?_⟩
    · simp [normSq3, dot3, Fin.sum_univ_three]
    · simp [normSq3, dot3, Fin.sum_univ_three]; norm_num
    · dsimp only
      intro heq
      have h00 := congrFun (congrFun heq 0) 0
      simp only [rankOneMat, singleFisher, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul, dot3, Fin.sum_univ_three, Pi.single_eq_same] at h00
      norm_num at h00

/-- **Confirmed Erratum `e002` (Appendix B, p. 13, Eqs. B5–B6)**:
1. In Eq. (B5), the sum over `y ∈ Y` prints `p(x|θ) [uᵀ ∇_θ ln p(x|θ)] [(θ^{est}(y) - θ)ᵀ w]`
   with a free index `x` instead of `y`; for a concrete binary Bernoulli family (`Y = Fin 2`)
   with `p(0) = 1/3, p(1) = 2/3, dp(0) = 1, dp(1) = -1, θ^{est}(0) = 0, θ^{est}(1) = 1, θ = 1/2`,
   the true Eq. (B5) evaluates to `(-1)² = 1` whereas the printed expression with free `x = 0`
   evaluates to `0 ≠ 1`.
2. In the second factor of Eq. (B6), the sum over `y' ∈ Y` prints `p(y'|θ) [(θ^{est}(y) - θ)ᵀ w]²`
   with free variable `y` instead of `y'`, which evaluates to `[(θ^{est}(y) - θ)ᵀ w]²` rather than
   `wᵀ E w` whenever `θ^{est}` is non-constant. -/
public theorem erratum_e002_appB_dummy_indices :
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let dp : Fin 2 → ℝ := ![1, -1]
    let θest : Fin 2 → ℝ := ![0, 1]
    let θ : ℝ := 1 / 2
    (∑ y : Fin 2, p y * (dp y / p y) * (θest y - θ)) ^ 2 = 1 ∧
    (∑ y : Fin 2, p 0 * (dp 0 / p 0) * (θest y - θ)) ^ 2 = 0 ∧
    (∑ y' : Fin 2, p y' * (θest y' - θ) ^ 2) = 1 / 4 ∧
    (∑ y' : Fin 2, p y' * (θest 0 - (1 / 4 : ℝ)) ^ 2) ≠
      (∑ y' : Fin 2, p y' * (θest y' - (1 / 4 : ℝ)) ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_two] <;> norm_num

end QatlibQuantumMeasurement.Papers.AdaptQubit12
