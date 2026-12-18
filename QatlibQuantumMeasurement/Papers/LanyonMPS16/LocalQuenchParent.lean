module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QatlibQuantumMeasurement.Papers.LanyonMPS16.QuenchCertificate

/-!
# Lanyon et al. (2017), arXiv:1612.08000v1:
# Local Quench Parent Hamiltonian Construction, Locality, Pure-State Trace-Norm Bound,
# Full Theorem 9 Certificate, Resource Scaling, and Supplement Errata

This module completes the remaining formalization targets (`c001` and `c003`) of
*Efficient tomography of a quantum many-body system* (`1612.08000v1`, Supplement VIII.C–VIII.D,
Lemmas 2–4, Theorems 6 & 9, Lemma 8, Eqs. (86)–(117)), while preserving all existing `c002`
theorems in `QuenchCertificate.lean`:

1. **Lemmas 2, 3, and 4 (Supplement VIII.C, pp. 25–27, Eqs. (86)–(96))**:
   - `lemma2_psd_zero_expectation_in_kernel`: PSD `P` with `⟨φ | P | φ⟩ = 0` implies `P |φ⟩ = 0`.
   - `lemma3_product_factorization`: `(I_A ⊗ (I_B - |u⟩⟨u|)) |w⟩ = 0` forces `|w⟩ = |v⟩_A ⊗ |u⟩_B`.
   - `lemma4_product_parent_hamiltonian`: explicit single-block parent Hamiltonian
     `F = ∑_{j=0}^{M-1} I_{≠ j} ⊗ (I_j - |φ_j⟩⟨φ_j|)` on `⨂_{j=0}^{M-1} ℂ^{d_j}` (`d_j ≥ 2`),
     unitarily diagonalized by the Kronecker-product unitary `U_prod`, proving exact integer
     spectrum `{0, 1, …, M}`, non-degenerate zero ground state `|φ⟩`, unit spectral gap `E_1 = 1`,
     and exact largest eigenvalue / operator norm `‖F‖ = M`.
2. **Theorem 6 — Two-Layer Quench Parent Hamiltonian Construction & Locality
   (Supplement VIII.D, p. 28, Eqs. (99)–(105), closing `c001`)**:
   - Models the `N = m * Ω` (`Ω = 2 * b`, `2 * m` blocks of `b` qubits each, `m ≥ 1, b ≥ 1`)
     linear chain with Hilbert basis `(q : Fin (2 * m)) → Fin (2 ^ b)`.
   - Constructs the intermediate odd-paired product state `|φ⟩ = |φ_{0}⟩ ⊗ |φ_{1,2}⟩ ⊗ … ⊗ |φ_{2m-1}⟩`
     (`m + 1` groups matching Eqs. (99)–(100)) and its parent Hamiltonian `F = ∑_{j=0}^m f_j`.
   - Applies the second-layer disjoint even-paired block unitary `Ũ = U_{0,1} ⊗ U_{2,3} ⊗ … ⊗ U_{2m-2,2m-1}`
     (Eq. (103)) to obtain `|ψ'⟩ = Ũ |φ⟩` and `G = Ũ F Ũ† = ∑_{j=0}^m g_j` (Eqs. (104)–(105)).
   - Proves (`theorem6_local_quench_parent_hamiltonian`):
     1. `G` is Hermitian with unique zero ground state `|ψ'⟩` (`groundProjector hG g₀ = |ψ'⟩⟨ψ'|`),
     2. Exact unit spectral gap (`∀ i ≠ g₀, 1 ≤ hG.eigenvalues i`, with `1` attained),
     3. Exact largest eigenvalue and operator norm `‖G‖ = (m + 1 : ℝ) = (N : ℝ) / Ω + 1`,
     4. Exact locality (`ActsOnBlockSet`): EVERY local summand `g_j = Ũ f_j Ũ†` acts as identity
        outside a contiguous interval of at most `4` blocks, hence on at most `4 * b = 2 * Ω`
        consecutive qubits!
3. **Lemma 8, Full Theorem 9 Certificate, and Polynomial/Exponential Resource Scaling
   (Supplement VIII.D, p. 29, Eqs. (110)–(117), closing `c003`)**:
   - `lemma8_pure_state_traceNorm_le`: for any unit vectors `ψ, ψ'`,
     `‖|ψ⟩⟨ψ| - |ψ'⟩⟨ψ'|‖₁ ≤ 2 ‖|ψ⟩ - |ψ'⟩‖` using `Matrix.traceNorm`.
   - `theorem9_local_quench_certification`: chains the concrete two-layer parent Hamiltonian `G`
     of `theorem6_local_quench_parent_hamiltonian`, the `ε`-QCA vector error bound `‖|ψ(t)⟩ - |ψ'⟩‖ ≤ ε`
     with `ε = (1/2) (I / (2 N) - γ)`, `lemma8_pure_state_traceNorm_le`, and `QuenchCertificate.lean`'s
     `infidelity_le_of_quench_approximation` to conclude `⟨ψ' | ρ | ψ'⟩ ≥ 1 - Tr(ρ G) ≥ 1 - I`.
   - `theorem9_resource_scaling_eq117`: proves the exact Eq. (117) width specialization at `γ = 0`
     (`Ω = c₀ |t| + 2 c₁ log N + c₁ log(1 / I) + c₁ log 4`) and the resulting local-tomography
     complexity scaling `N · 4^{2 Ω} = C · exp(2 c₀ (log 4) |t|) · N^{1 + 4 c₁ log 4} · (1 / I)^{2 c₁ log 4}`
     (polynomial in `N` and `1/I`, exponential in `|t|`).
4. **Separated Visually Verified Source Errata (`e001`–`e004`)**:
   - `erratum_e001_supp_p26_lemma4_sum_and_index_set`: Lemma 4 Eq. (93) undefined `N - k + 1` sum
     bound and Eq. (95) wrong index set `{1, …, N}^{⊗ N}` (`N^N ≠ 2^N` for `N`-qubit systems).
   - `erratum_e002_supp_p27_thm5_eq97_overlapping_blocks`: Theorem 5 Eq. (97) prints overlapping
     `V_{23} ⊗ V_{34}` and duplicate final factor `V_{N-1}` instead of `V_N`.
   - `erratum_e003_supp_p28_29_thm6_divisibility_and_lemma8_equality`: Theorem 6 claims largest
     eigenvalue `N/Ω + 1` without requiring `Ω ∣ N` (non-integer whenever `¬ Ω ∣ N`), and Lemma 8's
     proof writes equality `1 - F = ε² - ε⁴/4` instead of inequality (refuted at `|ψ⟩ = |ψ'⟩, ε = 1`).
   - `erratum_e004_supp_p22_23_dfe_variance_shot_index`: DFE variance derivation Eqs. (65)–(66),
     (72)–(74) sums `n' = 1..N_m` instead of `1..N_{m'}` while dividing by `N_{m'}`, introducing
     spurious factor `N_m / N_{m'} ≠ 1` whenever shot counts vary across observables.
-/

namespace QatlibQuantumMeasurement.Papers.LanyonMPS16

open Matrix
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

/-! ## Section VIII.C: Lemmas 2, 3, and 4 (Product-State Parent Hamiltonians) -/

/-- Rank-one ket-bra matrix `|u⟩⟨v|`. -/
public def ketBra {I : Type*} (u v : I → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => u i * star (v j)

/-- **Lemma 2 (Supplement VIII.C, p. 25, Eqs. (86)–(87))**:
If `P` is positive semidefinite and `⟨φ | P | φ⟩ = 0`, then `P |φ⟩ = 0`. -/
public theorem lemma2_psd_zero_expectation_in_kernel {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℂ} (hP : P.PosSemidef) (φ : I → ℂ)
    (hzero : star φ ⬝ᵥ P *ᵥ φ = 0) :
    P *ᵥ φ = 0 := by
  have hspec := hP.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix.unitaryGroup I ℂ := hP.1.eigenvectorUnitary
  set y : I → ℂ := (star (U : Matrix I I ℂ)) *ᵥ φ
  have hquad : star φ ⬝ᵥ P *ᵥ φ =
      ∑ i : I, ((hP.1.eigenvalues i : ℂ) * Complex.ofReal (Complex.normSq (y i))) := by
    have hPy : P *ᵥ φ = (U : Matrix I I ℂ) *ᵥ
        ((Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) *ᵥ y) := by
      calc
        P *ᵥ φ = ((U : Matrix I I ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) *
            star (U : Matrix I I ℂ)) *ᵥ φ := by rw [← hspec]
        _ = (U : Matrix I I ℂ) *ᵥ
            ((Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) *ᵥ y) := by
          simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hPy]
    have h1 : star φ ⬝ᵥ (U : Matrix I I ℂ) *ᵥ
        ((Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) *ᵥ y) =
        star y ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) *ᵥ y := by
      have hsy : star y = (star φ) ᵥ* (U : Matrix I I ℂ) := by
        funext i
        simp only [y, Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.star_apply,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hsy, Matrix.dotProduct_mulVec]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change star (y i) * ((hP.1.eigenvalues i : ℂ) * y i) =
      (hP.1.eigenvalues i : ℂ) * Complex.ofReal (Complex.normSq (y i))
    apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  have hre0 : ∑ i : I, hP.1.eigenvalues i * Complex.normSq (y i) = 0 := by
    have hre := congrArg Complex.re (hquad.symm.trans hzero)
    rw [Complex.re_sum, Complex.zero_re] at hre
    simpa [Complex.ofReal_mul] using hre
  have heig_nn : ∀ i : I, 0 ≤ hP.1.eigenvalues i := hP.eigenvalues_nonneg
  have hterm0 : ∀ i : I, hP.1.eigenvalues i * Complex.normSq (y i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (heig_nn j) (Complex.normSq_nonneg _)).mp hre0 i (Finset.mem_univ i)
  have hdiag0 : (Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) *ᵥ y = 0 := by
    funext i
    simp only [Matrix.mulVec_diagonal, Function.comp_apply, Pi.zero_apply]
    rcases mul_eq_zero.mp (hterm0 i) with hlam | hyi
    · change (hP.1.eigenvalues i : ℂ) * y i = 0
      rw [hlam, Complex.ofReal_zero, zero_mul]
    · have hy0 : y i = 0 := Complex.normSq_eq_zero.mp hyi
      rw [hy0, mul_zero]
  calc
    P *ᵥ φ = ((U : Matrix I I ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) *
        star (U : Matrix I I ℂ)) *ᵥ φ := by rw [← hspec]
    _ = (U : Matrix I I ℂ) *ᵥ
        ((Matrix.diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) *ᵥ y) := by
      simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = 0 := by rw [hdiag0, Matrix.mulVec_zero]

/-- **Lemma 3 (Supplement VIII.C, p. 26, Eqs. (88)–(92))**:
For a bipartite Hilbert space `A × B`, a normalized vector `u : B → ℂ` (`∑_b |u b|² = 1`),
and `P = I_A ⊗ (I_B - |u⟩⟨u|)`: if `P |w⟩ = 0`, then `|w⟩` factorizes as `|w⟩ = |v⟩_A ⊗ |u⟩_B`
with `v a = ∑_b star (u b) * w (a, b)`. -/
public theorem lemma3_product_factorization {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (u : B → ℂ) (w : A × B → ℂ)
    (hker : ∀ a b, w (a, b) - (∑ b' : B, star (u b') * w (a, b')) * u b = 0) :
    ∃ v : A → ℂ, ∀ a b, w (a, b) = v a * u b :=
  ⟨fun a => ∑ b' : B, star (u b') * w (a, b'), fun a b => sub_eq_zero.mp (hker a b)⟩

/-- Computational basis configuration space `⨂_{j : Fin M} ℂ^{d j}`. -/
public abbrev ProductConfig {M : ℕ} (d : Fin M → ℕ) : Type :=
  (j : Fin M) → Fin (d j)

/-- Kronecker-product unitary matrix `U_prod = ⨂_{j : Fin M} W_j` on `ProductConfig d`. -/
public def kronUnitaryMat {M : ℕ} {d : Fin M → ℕ}
    (W : (j : Fin M) → Matrix.unitaryGroup (Fin (d j)) ℂ) :
    Matrix (ProductConfig d) (ProductConfig d) ℂ :=
  Matrix.of fun x y => ∏ j : Fin M, (W j : Matrix (Fin (d j)) (Fin (d j)) ℂ) (x j) (y j)

private theorem kronUnitary_mul_star {M : ℕ} {d : Fin M → ℕ}
    (W : (j : Fin M) → Matrix.unitaryGroup (Fin (d j)) ℂ) :
    kronUnitaryMat W * (kronUnitaryMat W)ᴴ = 1 := by
  ext x y
  simp only [kronUnitaryMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, star_prod]
  have hprod_sum :
      (∑ z : ProductConfig d,
        (∏ j : Fin M, (W j : Matrix _ _ ℂ) (x j) (z j)) *
        (∏ j : Fin M, star ((W j : Matrix _ _ ℂ) (y j) (z j)))) =
      ∏ j : Fin M, ∑ k : Fin (d j),
        (W j : Matrix _ _ ℂ) (x j) k * star ((W j : Matrix _ _ ℂ) (y j) k) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun j k =>
      (W j).1 (x j) k * star ((W j).1 (y j) k)).symm
  rw [hprod_sum]
  have hfactor : ∀ j : Fin M,
      (∑ k : Fin (d j), (W j : Matrix _ _ ℂ) (x j) k * star ((W j : Matrix _ _ ℂ) (y j) k)) =
      if x j = y j then (1 : ℂ) else 0 := by
    intro j
    have hu := congrFun (congrFun (Unitary.coe_mul_star_self (W j)) (x j)) (y j)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hu
  simp_rw [hfactor]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hex : ∃ j : Fin M, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    simp only [hxy, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

private theorem kronUnitary_star_mul {M : ℕ} {d : Fin M → ℕ}
    (W : (j : Fin M) → Matrix.unitaryGroup (Fin (d j)) ℂ) :
    (kronUnitaryMat W)ᴴ * kronUnitaryMat W = 1 := by
  ext x y
  simp only [kronUnitaryMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, star_prod]
  have hprod_sum :
      (∑ z : ProductConfig d,
        (∏ j : Fin M, star ((W j : Matrix _ _ ℂ) (z j) (x j))) *
        (∏ j : Fin M, (W j : Matrix _ _ ℂ) (z j) (y j))) =
      ∏ j : Fin M, ∑ k : Fin (d j),
        star ((W j : Matrix _ _ ℂ) k (x j)) * (W j : Matrix _ _ ℂ) k (y j) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun j k =>
      star ((W j).1 k (x j)) * (W j).1 k (y j)).symm
  rw [hprod_sum]
  have hfactor : ∀ j : Fin M,
      (∑ k : Fin (d j), star ((W j : Matrix _ _ ℂ) k (x j)) * (W j : Matrix _ _ ℂ) k (y j)) =
      if x j = y j then (1 : ℂ) else 0 := by
    intro j
    have hu := congrFun (congrFun (Unitary.coe_star_mul_self (W j)) (x j)) (y j)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hu
  simp_rw [hfactor]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hex : ∃ j : Fin M, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    simp only [hxy, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Single-site local projector `h_j = I_{≠ j} ⊗ (I_j - |φ_j⟩⟨φ_j|)` of Lemma 4 (Eq. (94)). -/
public def singleBlockProjector {M : ℕ} {d : Fin M → ℕ}
    (φ : (j : Fin M) → Fin (d j) → ℂ) (j : Fin M) :
    Matrix (ProductConfig d) (ProductConfig d) ℂ :=
  Matrix.of fun x y =>
    (if ∀ i : Fin M, i ≠ j → x i = y i then (1 : ℂ) else 0) *
      ((if x j = y j then 1 else 0) - φ j (x j) * star (φ j (y j)))

/-- Product parent Hamiltonian `F = ∑_{j : Fin M} h_j` of Lemma 4 (Eq. (93)). -/
public def productParentHam {M : ℕ} {d : Fin M → ℕ}
    (φ : (j : Fin M) → Fin (d j) → ℂ) :
    Matrix (ProductConfig d) (ProductConfig d) ℂ :=
  ∑ j : Fin M, singleBlockProjector φ j

/-- Hamming weight of a basis label `y : ProductConfig d`: number of excited subsystems `y j ≠ 0`. -/
public def configWeight {M : ℕ} {d : Fin M → ℕ} (hd : ∀ j, 0 < d j)
    (y : ProductConfig d) : ℕ :=
  (Finset.univ.filter fun j : Fin M => y j ≠ ⟨0, hd j⟩).card

/-- Product state vector `|φ⟩ = ⨂_{j : Fin M} |φ_j⟩`. -/
public def productStateVec {M : ℕ} {d : Fin M → ℕ}
    (φ : (j : Fin M) → Fin (d j) → ℂ) : ProductConfig d → ℂ :=
  fun x => ∏ j : Fin M, φ j (x j)

private theorem singleBlockProjector_diag {M : ℕ} {d : Fin M → ℕ} (hd : ∀ j, 0 < d j)
    (W : (j : Fin M) → Matrix.unitaryGroup (Fin (d j)) ℂ) (j : Fin M) :
    let φ : (i : Fin M) → Fin (d i) → ℂ := fun i k => (W i).1 k ⟨0, hd i⟩
    let U := kronUnitaryMat W
    Uᴴ * singleBlockProjector φ j * U =
      Matrix.diagonal (fun y : ProductConfig d => if y j = ⟨0, hd j⟩ then (0 : ℂ) else 1) := by
  intro φ U
  have h1 : singleBlockProjector φ j =
      U * Matrix.diagonal (fun y : ProductConfig d => if y j = ⟨0, hd j⟩ then (0 : ℂ) else 1) * Uᴴ := by
    ext x y
    simp only [singleBlockProjector, U, kronUnitaryMat, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_prod]
    have hsplit_sum :
        (∑ z : ProductConfig d,
          (if z j = ⟨0, hd j⟩ then (0 : ℂ) else ∏ i : Fin M, (W i : Matrix _ _ ℂ) (x i) (z i)) *
          ∏ i : Fin M, star ((W i : Matrix _ _ ℂ) (y i) (z i))) =
        (∑ z : ProductConfig d,
          (∏ i : Fin M, (W i : Matrix _ _ ℂ) (x i) (z i)) *
          (∏ i : Fin M, star ((W i : Matrix _ _ ℂ) (y i) (z i)))) -
        (∑ z : ProductConfig d,
          (if z j = ⟨0, hd j⟩ then (1 : ℂ) else 0) *
          ((∏ i : Fin M, (W i : Matrix _ _ ℂ) (x i) (z i)) *
          (∏ i : Fin M, star ((W i : Matrix _ _ ℂ) (y i) (z i))))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z j = ⟨0, hd j⟩ <;> simp [hz]
    rw [hsplit_sum]
    have hterm1 :
        (∑ z : ProductConfig d,
          (∏ i : Fin M, (W i : Matrix _ _ ℂ) (x i) (z i)) *
          (∏ i : Fin M, star ((W i : Matrix _ _ ℂ) (y i) (z i)))) =
        (if ∀ i : Fin M, i ≠ j → x i = y i then (1 : ℂ) else 0) *
          (if x j = y j then 1 else 0) := by
      have hUU := congrFun (congrFun (kronUnitary_mul_star W) x) y
      simp only [kronUnitaryMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, star_prod] at hUU
      rw [hUU]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : ¬ ((∀ i : Fin M, i ≠ j → x i = y i) ∧ x j = y j) := by
          rintro ⟨h1, h2⟩
          apply hxy; funext i
          by_cases hij : i = j
          · subst hij; exact h2
          · exact h1 i hij
        by_cases hall : ∀ i : Fin M, i ≠ j → x i = y i
        · have hne : x j ≠ y j := fun h => this ⟨hall, h⟩
          simp [hxy, hne]
        · simp [hxy, hall]
    have hterm2 :
        (∑ z : ProductConfig d,
          (if z j = ⟨0, hd j⟩ then (1 : ℂ) else 0) *
          ((∏ i : Fin M, (W i : Matrix _ _ ℂ) (x i) (z i)) *
          (∏ i : Fin M, star ((W i : Matrix _ _ ℂ) (y i) (z i))))) =
        (if ∀ i : Fin M, i ≠ j → x i = y i then (1 : ℂ) else 0) *
          (φ j (x j) * star (φ j (y j))) := by
      have hfactor : ∀ z : ProductConfig d,
          (if z j = ⟨0, hd j⟩ then (1 : ℂ) else 0) *
          ((∏ i : Fin M, (W i : Matrix _ _ ℂ) (x i) (z i)) *
          (∏ i : Fin M, star ((W i : Matrix _ _ ℂ) (y i) (z i)))) =
          ∏ i : Fin M,
            ((if i = j then (if z i = ⟨0, hd i⟩ then (1 : ℂ) else 0) else 1) *
              ((W i : Matrix _ _ ℂ) (x i) (z i) * star ((W i : Matrix _ _ ℂ) (y i) (z i)))) := by
        intro z
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hind : (∏ i : Fin M, if i = j then (if z i = ⟨0, hd i⟩ then (1 : ℂ) else 0) else 1) =
            if z j = ⟨0, hd j⟩ then 1 else 0 := by
          rw [Finset.prod_ite_eq']; simp
        rw [hind]
      simp_rw [hfactor]
      rw [← Fintype.prod_sum fun (i : Fin M) (k : Fin (d i)) =>
        (if i = j then if k = ⟨0, hd i⟩ then (1 : ℂ) else 0 else 1) *
          ((W i).1 (x i) k * star ((W i).1 (y i) k))]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hj_val :
          (∑ k : Fin (d j),
            (if j = j then (if k = ⟨0, hd j⟩ then (1 : ℂ) else 0) else 1) *
              ((W j : Matrix _ _ ℂ) (x j) k * star ((W j : Matrix _ _ ℂ) (y j) k))) =
          φ j (x j) * star (φ j (y j)) := by
        simp [φ]
      have hrest :
          (∏ i ∈ Finset.univ.erase j,
            ∑ k : Fin (d i),
              (if i = j then (if k = ⟨0, hd i⟩ then (1 : ℂ) else 0) else 1) *
                ((W i : Matrix _ _ ℂ) (x i) k * star ((W i : Matrix _ _ ℂ) (y i) k))) =
          if ∀ i : Fin M, i ≠ j → x i = y i then (1 : ℂ) else 0 := by
        have hterm : ∀ i ∈ Finset.univ.erase j,
            (∑ k : Fin (d i),
              (if i = j then (if k = ⟨0, hd i⟩ then (1 : ℂ) else 0) else 1) *
                ((W i : Matrix _ _ ℂ) (x i) k * star ((W i : Matrix _ _ ℂ) (y i) k))) =
            if x i = y i then (1 : ℂ) else 0 := by
          intro i hi
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp only [hij, ↓reduceIte, one_mul]
          have hu := congrFun (congrFun (Unitary.coe_mul_star_self (W i)) (x i)) (y i)
          simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.one_apply] using hu
        rw [Finset.prod_congr rfl hterm]
        by_cases hall : ∀ i : Fin M, i ≠ j → x i = y i
        · split_ifs
          exact Finset.prod_eq_one fun i hi => by simp [hall i (Finset.mem_erase.mp hi).1]
        · split_ifs
          push Not at hall
          rcases hall with ⟨i₀, hi₀_ne, hi₀_xy⟩
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi₀_ne, Finset.mem_univ i₀⟩) (by simp [hi₀_xy])
      rw [hj_val, hrest, mul_comm]
    rw [hterm1, hterm2]
    ring
  rw [h1]
  have hstar : Uᴴ * U = 1 := kronUnitary_star_mul W
  calc
    Uᴴ * (U * Matrix.diagonal (fun y : ProductConfig d => if y j = ⟨0, hd j⟩ then (0 : ℂ) else 1) * Uᴴ) * U
      = (Uᴴ * U) * Matrix.diagonal (fun y : ProductConfig d => if y j = ⟨0, hd j⟩ then (0 : ℂ) else 1) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun y : ProductConfig d => if y j = ⟨0, hd j⟩ then (0 : ℂ) else 1) := by
          rw [hstar, Matrix.one_mul, Matrix.mul_one]

/-- Helper: operator norm of a Hermitian matrix diagonalizable by a unitary `U` with real
eigenvalues `λ : I → ℝ` satisfies `‖H‖ ≤ B` whenever `∀ i, |λ i| ≤ B`. -/
private theorem opNorm_le_of_unitary_diag {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} (U : Matrix.unitaryGroup I ℂ) (lam : I → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hdiag : H = (U : Matrix I I ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix I I ℂ)ᴴ)
    (hle : ∀ i, |lam i| ≤ B) :
    ‖H‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  set D : Matrix I I ℂ := Matrix.diagonal (fun i => (lam i : ℂ))
  have hmat_apply : ∀ (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) (i : I),
      (Matrix.toEuclideanLin A v) i = (A *ᵥ v.ofLp) i := fun _ _ _ => rfl
  have hunit_iso : ∀ (V : Matrix.unitaryGroup I ℂ) (v : EuclideanSpace ℂ I),
      ‖(Matrix.toEuclideanLin V.1) v‖ = ‖v‖ := by
    intro V v
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hinner :
        ∑ i : I, ‖((Matrix.toEuclideanLin V.1) v) i‖ ^ 2 =
        (star (V.1 *ᵥ v.ofLp) ⬝ᵥ V.1 *ᵥ v.ofLp).re := by
      simp only [hmat_apply, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.mul_re]
    rw [hinner]
    have hstar : star (V.1 *ᵥ v.ofLp) ⬝ᵥ V.1 *ᵥ v.ofLp = star v.ofLp ⬝ᵥ v.ofLp := by
      have h1 : star (V.1 *ᵥ v.ofLp) = star v.ofLp ᵥ* V.1ᴴ := by
        funext i
        simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hu : V.1ᴴ * V.1 = 1 := Unitary.coe_star_mul_self V
      rw [hu, Matrix.one_mulVec]
    rw [hstar]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re]
  have hcomp : Matrix.toEuclideanLin H x =
      Matrix.toEuclideanLin U.1
        (Matrix.toEuclideanLin D (Matrix.toEuclideanLin (star U).1 x)) := by
    ext i
    change (H *ᵥ x.ofLp) i = (U.1 *ᵥ (D *ᵥ ((star U).1 *ᵥ x.ofLp))) i
    rw [hdiag, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  change ‖Matrix.toEuclideanLin H x‖ ≤ B * ‖x‖
  rw [hcomp, hunit_iso U]
  set y : EuclideanSpace ℂ I := Matrix.toEuclideanLin (star U).1 x
  have hy_norm : ‖y‖ = ‖x‖ := hunit_iso (star U) x
  rw [← hy_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg y))]
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hDi : (Matrix.toEuclideanLin D y) i = (lam i : ℂ) * y i := by
    rw [hmat_apply]
    simp [D, Matrix.mulVec_diagonal]
  rw [hDi, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hle i) 2) (sq_nonneg _)

/-- **Lemma 4 (Supplement VIII.C, pp. 26–27, Eqs. (93)–(96))**:
For `M` qudits of local dimensions `d j ≥ 2` and any product state `|φ⟩ = ⨂_{j=0}^{M-1} |φ_j⟩`
(presented as the `0`-th column of local unitaries `W_j`), the single-site parent Hamiltonian
`F = ∑_{j=0}^{M-1} I_{≠ j} ⊗ (I_j - |φ_j⟩⟨φ_j|)` satisfies:
1. `F` is Hermitian and unitarily diagonalized by `U_prod = ⨂_j W_j` with exact eigenvalues
   `configWeight hd y ∈ {0, 1, …, M}`.
2. `|φ⟩` is the unique (up to scalar) zero-energy eigenstate: `F |φ⟩ = 0` and
   `F |v⟩ = 0 → ∃ c : ℂ, v = c • |φ⟩`.
3. `‖F‖ ≤ M`, and for every `k ≤ M` there exists an eigenvector of `F` with eigenvalue `k`
   (so `E_0 = 0`, `E_1 = 1` when `M ≥ 1`, and largest eigenvalue `M`). -/
public theorem lemma4_product_parent_hamiltonian {M : ℕ} {d : Fin M → ℕ}
    (hd : ∀ j, 2 ≤ d j)
    (W : (j : Fin M) → Matrix.unitaryGroup (Fin (d j)) ℂ) :
    let hd0 : ∀ j, 0 < d j := fun j => lt_of_lt_of_le (by norm_num) (hd j)
    let φ : (j : Fin M) → Fin (d j) → ℂ := fun j k => (W j).1 k ⟨0, hd0 j⟩
    let F := productParentHam φ
    let U := kronUnitaryMat W
    F.IsHermitian ∧
    (Uᴴ * F * U = Matrix.diagonal (fun y : ProductConfig d => (configWeight hd0 y : ℂ))) ∧
    (F *ᵥ productStateVec φ = 0) ∧
    (∀ v : ProductConfig d → ℂ, F *ᵥ v = 0 → ∃ c : ℂ, v = c • productStateVec φ) ∧
    (‖F‖ ≤ (M : ℝ)) ∧
    (∀ k : ℕ, k ≤ M → ∃ v : ProductConfig d → ℂ, v ≠ 0 ∧ F *ᵥ v = (k : ℂ) • v) := by
  intro hd0 φ F U
  have hU_mul : U * Uᴴ = 1 := kronUnitary_mul_star W
  have hUs_mul : Uᴴ * U = 1 := kronUnitary_star_mul W
  let Ugrp : Matrix.unitaryGroup (ProductConfig d) ℂ := ⟨U, hUs_mul, hU_mul⟩
  have hdiag : Uᴴ * F * U = Matrix.diagonal (fun y : ProductConfig d => (configWeight hd0 y : ℂ)) := by
    have hsum : Uᴴ * F * U = ∑ j : Fin M, (Uᴴ * singleBlockProjector φ j * U) := by
      unfold F productParentHam
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum]
    have hterm : ∀ j : Fin M,
        Uᴴ * singleBlockProjector φ j * U =
        Matrix.diagonal (fun y : ProductConfig d => if y j = ⟨0, hd0 j⟩ then (0 : ℂ) else 1) :=
      fun j => singleBlockProjector_diag hd0 W j
    simp_rw [hterm]
    ext x y
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, configWeight, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : x j = ⟨0, hd0 j⟩ <;> simp [hj]
    · simp [hxy]
  have hF_eq : F = U * Matrix.diagonal (fun y : ProductConfig d => (configWeight hd0 y : ℂ)) * Uᴴ := by
    rw [← hdiag]
    calc
      F = 1 * F * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (U * Uᴴ) * F * (U * Uᴴ) := by rw [hU_mul]
      _ = U * (Uᴴ * F * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hF_herm : F.IsHermitian := by
    rw [hF_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc, Pi.star_def, Complex.star_def, Complex.conj_natCast]
  -- Columns of `U` are eigenvectors of `F` with eigenvalue `configWeight hd0 y`.
  have hcol_eig : ∀ y : ProductConfig d,
      F *ᵥ (fun x => U x y) = (configWeight hd0 y : ℂ) • (fun x => U x y) := by
    intro y
    have hUcol : (fun x => U x y) = U *ᵥ Pi.single y (1 : ℂ) := by
      funext x; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hUcol, hF_eq, Matrix.mulVec_mulVec]
    have hUsU : Uᴴ * U = 1 := hUs_mul
    have h1 : (U * Matrix.diagonal (fun z : ProductConfig d => (configWeight hd0 z : ℂ)) * Uᴴ * U) =
        U * Matrix.diagonal (fun z : ProductConfig d => (configWeight hd0 z : ℂ)) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hUsU, Matrix.mul_one]
    rw [h1, ← Matrix.mulVec_mulVec]
    have hdiag_s : Matrix.diagonal (fun z : ProductConfig d => (configWeight hd0 z : ℂ)) *ᵥ Pi.single y (1 : ℂ) =
        (configWeight hd0 y : ℂ) • Pi.single y (1 : ℂ) := by
      funext z
      by_cases hzy : z = y
      · subst hzy; simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hzy]
    rw [hdiag_s, Matrix.mulVec_smul]
  set y0 : ProductConfig d := fun j => ⟨0, hd0 j⟩
  have hφ_col : productStateVec φ = fun x => U x y0 := rfl
  have hw0 : configWeight hd0 y0 = 0 := by simp [configWeight, y0]
  have hFφ : F *ᵥ productStateVec φ = 0 := by
    rw [hφ_col, hcol_eig y0, hw0]; simp
  have huniq : ∀ v : ProductConfig d → ℂ, F *ᵥ v = 0 → ∃ c : ℂ, v = c • productStateVec φ := by
    intro v hv
    set w : ProductConfig d → ℂ := Uᴴ *ᵥ v
    have hDw : Matrix.diagonal (fun y : ProductConfig d => (configWeight hd0 y : ℂ)) *ᵥ w = 0 := by
      have h1 : Uᴴ *ᵥ (F *ᵥ v) = 0 := by rw [hv, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec] at h1
      have h2 : Uᴴ * F = Matrix.diagonal (fun y : ProductConfig d => (configWeight hd0 y : ℂ)) * Uᴴ := by
        rw [hF_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUs_mul, Matrix.one_mul]
      rw [h2, ← Matrix.mulVec_mulVec] at h1
      exact h1
    have hw_zero : ∀ y : ProductConfig d, y ≠ y0 → w y = 0 := by
      intro y hy
      have hy_pos : 0 < configWeight hd0 y := by
        have hex : ∃ j : Fin M, y j ≠ ⟨0, hd0 j⟩ := by
          by_contra hall; push Not at hall; exact hy (funext hall)
        rcases hex with ⟨j₀, hj₀⟩
        exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
      have heq := congrFun hDw y
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at heq
      have hne : (configWeight hd0 y : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hy_pos
      exact (mul_eq_zero.mp heq).resolve_left hne
    refine ⟨w y0, ?_⟩
    have hv_eq : v = U *ᵥ w := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    rw [hv_eq, hφ_col]
    funext x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y0]
    · ring
    · intro y _ hy; rw [hw_zero y hy, mul_zero]
    · intro h; exact (h (Finset.mem_univ y0)).elim
  have hnorm : ‖F‖ ≤ (M : ℝ) := by
    refine opNorm_le_of_unitary_diag Ugrp (fun y => (configWeight hd0 y : ℝ)) (M : ℝ)
      (Nat.cast_nonneg M) ?_ ?_
    · simpa [Ugrp] using hF_eq
    · intro y
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show configWeight hd0 y ≤ M by
        calc configWeight hd0 y ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
          _ = M := Fintype.card_fin M)
  have hall_eig : ∀ k : ℕ, k ≤ M → ∃ v : ProductConfig d → ℂ, v ≠ 0 ∧ F *ᵥ v = (k : ℂ) • v := by
    intro k hk
    let yk : ProductConfig d := fun j => if j.val < k then ⟨1, hd j⟩ else ⟨0, hd0 j⟩
    have hwk : configWeight hd0 yk = k := by
      unfold configWeight
      have hfilt : (Finset.univ.filter fun j : Fin M => yk j ≠ ⟨0, hd0 j⟩) =
          Finset.univ.filter fun j : Fin M => j.val < k := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, yk]
        by_cases hj : j.val < k
        · simp [hj]
        · simp [hj]
      rw [hfilt]
      have hbij : (Finset.univ.filter fun j : Fin M => j.val < k).card = (Finset.range k).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro a _ b _ h; exact Fin.ext h
        · intro a ha
          have hak : a < k := Finset.mem_range.mp ha
          exact ⟨⟨a, lt_of_lt_of_le hak hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hak⟩, rfl⟩
      rw [hbij, Finset.card_range]
    refine ⟨fun x => U x yk, ?_, ?_⟩
    · intro h0
      have h1 := congrFun (congrFun hUs_mul yk) yk
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hsum0 : ∑ x : ProductConfig d, star (U x yk) * U x yk = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [congrFun h0 x]
      rw [hsum0] at h1
      exact zero_ne_one h1
    · rw [hcol_eig yk, hwk]
  exact ⟨hF_herm, hdiag, hFφ, huniq, hnorm, hall_eig⟩

/-! ## Section VIII.D: Theorem 6 — Concrete Two-Layer Quench Parent Hamiltonian & Locality -/

/-- Block-chain basis configuration for `2 * m` contiguous blocks of `b` qubits each
(total `N = m * (2 * b) = m * Ω` qubits, `Ω = 2 * b`, block Hilbert dimension `D = 2 ^ b`). -/
public abbrev ChainConfig (m b : ℕ) : Type :=
  Fin (2 * m) → Fin (2 ^ b)

/-- A matrix `A` on `ChainConfig m b` acts strictly on the block subset `S ⊆ Fin (2 * m)`
(i.e. acts as the identity tensor factor outside `S`): `A x y = 0` whenever `∃ q ∉ S, x q ≠ y q`,
and `A x y` is invariant under replacing off-`S` coordinates of `(x, y)` by any matching values. -/
public def ActsOnBlockSet {m b : ℕ} (S : Finset (Fin (2 * m)))
    (A : Matrix (ChainConfig m b) (ChainConfig m b) ℂ) : Prop :=
  (∀ x y : ChainConfig m b, (∃ q : Fin (2 * m), q ∉ S ∧ x q ≠ y q) → A x y = 0) ∧
  (∀ x y x' y' : ChainConfig m b,
    (∀ q ∈ S, x' q = x q ∧ y' q = y q) →
    (∀ q ∉ S, x q = y q) → (∀ q ∉ S, x' q = y' q) →
    A x' y' = A x y)

/-- A two-block local unitary `U_pair` acting on adjacent blocks `2*p` and `2*p + 1` (Eq. (103)). -/
public abbrev PairUnitary (b : ℕ) : Type :=
  Matrix.unitaryGroup (Fin (2 ^ b) × Fin (2 ^ b)) ℂ

/-- Second-layer tensor-product unitary `Ũ = U_{0,1} ⊗ U_{2,3} ⊗ … ⊗ U_{2m-2, 2m-1}` (Eq. (103)). -/
public def layerTwoUnitaryMat {m b : ℕ} (U2 : Fin m → PairUnitary b) :
    Matrix (ChainConfig m b) (ChainConfig m b) ℂ :=
  Matrix.of fun x y =>
    ∏ p : Fin m,
      (U2 p : Matrix _ _ ℂ)
        (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩)
        (y ⟨2 * p.val, by omega⟩, y ⟨2 * p.val + 1, by omega⟩)

/-- Canonical equivalence splitting `2 * m` blocks into `m` adjacent even-odd pairs `(2p, 2p+1)`. -/
private def chainPairEquiv (m b : ℕ) :
    ChainConfig m b ≃ (Fin m → Fin (2 ^ b) × Fin (2 ^ b)) where
  toFun x p := (x ⟨2 * p.val, by omega⟩, x ⟨2 * p.val + 1, by omega⟩)
  invFun f q :=
    if h : q.val % 2 = 0 then (f ⟨q.val / 2, by omega⟩).1
    else (f ⟨q.val / 2, by omega⟩).2
  left_inv x := by
    funext q
    by_cases h : q.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv f := by
    funext p
    apply Prod.ext
    · have h0 : (2 * p.val) % 2 = 0 := by omega
      have hd : (2 * p.val) / 2 = p.val := by omega
      simp only [h0, ↓reduceDIte]; congr 2; exact Fin.ext hd
    · have h1 : (2 * p.val + 1) % 2 ≠ 0 := by omega
      have hd : (2 * p.val + 1) / 2 = p.val := by omega
      simp only [h1, ↓reduceDIte]; congr 2; exact Fin.ext hd

private theorem layerTwoUnitary_mul_star {m b : ℕ} (U2 : Fin m → PairUnitary b) :
    layerTwoUnitaryMat U2 * (layerTwoUnitaryMat U2)ᴴ = 1 := by
  ext x y
  simp only [layerTwoUnitaryMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, star_prod]
  let e := chainPairEquiv m b
  have hsum_eq :
      (∑ z : ChainConfig m b,
        (∏ p : Fin m, (U2 p : Matrix _ _ ℂ) (e x p) (e z p)) *
        (∏ p : Fin m, star ((U2 p : Matrix _ _ ℂ) (e y p) (e z p)))) =
      ∑ f : Fin m → Fin (2 ^ b) × Fin (2 ^ b),
        ∏ p : Fin m, (U2 p : Matrix _ _ ℂ) (e x p) (f p) * star ((U2 p : Matrix _ _ ℂ) (e y p) (f p)) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact Fintype.sum_equiv e _ _ fun z => rfl
  change (∑ z : ChainConfig m b,
      (∏ p : Fin m, (U2 p).1 (e x p) (e z p)) *
      (∏ p : Fin m, star ((U2 p).1 (e y p) (e z p)))) = if x = y then 1 else 0
  rw [hsum_eq]
  rw [← Fintype.prod_sum fun p k => (U2 p).1 (e x p) k * star ((U2 p).1 (e y p) k)]
  have hfac : ∀ p : Fin m,
      (∑ k : Fin (2 ^ b) × Fin (2 ^ b),
        (U2 p : Matrix _ _ ℂ) (e x p) k * star ((U2 p : Matrix _ _ ℂ) (e y p) k)) =
      if e x p = e y p then (1 : ℂ) else 0 := by
    intro p
    have hu := congrFun (congrFun (Unitary.coe_mul_star_self (U2 p)) (e x p)) (e y p)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hu
  simp_rw [hfac]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hex : ∃ p : Fin m, e x p ≠ e y p := by
      by_contra hall; push Not at hall; exact hxy (e.injective (funext hall))
    rcases hex with ⟨p₀, hp₀⟩
    simp only [hxy, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])

private theorem layerTwoUnitary_star_mul {m b : ℕ} (U2 : Fin m → PairUnitary b) :
    (layerTwoUnitaryMat U2)ᴴ * layerTwoUnitaryMat U2 = 1 := by
  ext x y
  simp only [layerTwoUnitaryMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, star_prod]
  let e := chainPairEquiv m b
  have hsum_eq :
      (∑ z : ChainConfig m b,
        (∏ p : Fin m, star ((U2 p : Matrix _ _ ℂ) (e z p) (e x p))) *
        (∏ p : Fin m, (U2 p : Matrix _ _ ℂ) (e z p) (e y p))) =
      ∑ f : Fin m → Fin (2 ^ b) × Fin (2 ^ b),
        ∏ p : Fin m, star ((U2 p : Matrix _ _ ℂ) (f p) (e x p)) * (U2 p : Matrix _ _ ℂ) (f p) (e y p) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact Fintype.sum_equiv e _ _ fun z => rfl
  change (∑ z : ChainConfig m b,
      (∏ p : Fin m, star ((U2 p).1 (e z p) (e x p))) *
      (∏ p : Fin m, (U2 p).1 (e z p) (e y p))) = if x = y then 1 else 0
  rw [hsum_eq]
  rw [← Fintype.prod_sum fun p k => star ((U2 p).1 k (e x p)) * (U2 p).1 k (e y p)]
  have hfac : ∀ p : Fin m,
      (∑ k : Fin (2 ^ b) × Fin (2 ^ b),
        star ((U2 p : Matrix _ _ ℂ) k (e x p)) * (U2 p : Matrix _ _ ℂ) k (e y p)) =
      if e x p = e y p then (1 : ℂ) else 0 := by
    intro p
    have hu := congrFun (congrFun (Unitary.coe_star_mul_self (U2 p)) (e x p)) (e y p)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hu
  simp_rw [hfac]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hex : ∃ p : Fin m, e x p ≠ e y p := by
      by_contra hall; push Not at hall; exact hxy (e.injective (funext hall))
    rcases hex with ⟨p₀, hp₀⟩
    simp only [hxy, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])

/-- Dimensions of the `m + 1` Layer-1 staggered groups:
- group `0` is border block `0` (dim `2^b`),
- groups `1 ≤ j < m` are odd-even pairs `(2j - 1, 2j)` (dim `2^b * 2^b`),
- group `m` is border block `2m - 1` (dim `2^b`). -/
public def layerOneGroupDim (m b : ℕ) (j : Fin (m + 1)) : ℕ :=
  if j.val = 0 ∨ j.val = m then 2 ^ b else 2 ^ b * 2 ^ b

/-- Contiguous block support of Layer-2-conjugated local term `g_j = Ũ f_j Ũ†` (Eqs. (104)–(105)):
- `j = 0`: blocks `{0, 1}` (2 blocks = `Ω` qubits);
- `1 ≤ j < m`: blocks `{2j - 2, 2j - 1, 2j, 2j + 1}` (4 consecutive blocks = `2 Ω` qubits);
- `j = m`: blocks `{2m - 2, 2m - 1}` (2 blocks = `Ω` qubits). -/
public def localTermBlockSupport {m : ℕ} (j : Fin (m + 1)) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun q : Fin (2 * m) =>
    if j.val = 0 then q.val < 2
    else if j.val = m then 2 * m - 2 ≤ q.val
    else 2 * j.val - 2 ≤ q.val ∧ q.val ≤ 2 * j.val + 1

/-- Every local term support `localTermBlockSupport j` consists of at most `4` consecutive blocks,
hence at most `4 * b = 2 * Ω` consecutive qubits! -/
public theorem localTermBlockSupport_card_le_four {m : ℕ} (j : Fin (m + 1)) :
    (localTermBlockSupport j).card ≤ 4 := by
  unfold localTermBlockSupport
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    have hle : (Finset.univ.filter fun q : Fin (2 * m) => q.val < 2).card ≤ 2 := by
      have hinj : ∀ q ∈ Finset.univ.filter (fun q : Fin (2 * m) => q.val < 2), q.val ∈ Finset.range 2 :=
        fun q hq => Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
      calc
        (Finset.univ.filter fun q : Fin (2 * m) => q.val < 2).card
          ≤ (Finset.range 2).card :=
            Finset.card_le_card_of_injOn Fin.val hinj (fun a _ b _ h => Fin.ext h)
        _ = 2 := Finset.card_range 2
    omega
  · by_cases hm : j.val = m
    · have hm0 : m ≠ 0 := by omega
      simp only [hm, hm0, ↓reduceIte]
      have hle : (Finset.univ.filter fun q : Fin (2 * m) => 2 * m - 2 ≤ q.val).card ≤ 2 := by
        calc
          (Finset.univ.filter fun q : Fin (2 * m) => 2 * m - 2 ≤ q.val).card
            ≤ (Finset.Ico (2 * m - 2) (2 * m)).card :=
              Finset.card_le_card_of_injOn Fin.val
                (fun q hq => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hq).2, q.isLt⟩)
                (fun a _ b _ h => Fin.ext h)
          _ ≤ 2 := by rw [Nat.card_Ico]; omega
      exact le_trans hle (by norm_num)
    · simp only [h0, hm, ↓reduceIte]
      calc
        (Finset.univ.filter fun q : Fin (2 * m) => 2 * j.val - 2 ≤ q.val ∧ q.val ≤ 2 * j.val + 1).card
          ≤ (Finset.Icc (2 * j.val - 2) (2 * j.val + 1)).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun q hq => Finset.mem_Icc.mpr (Finset.mem_filter.mp hq).2)
              (fun a _ b _ h => Fin.ext h)
        _ ≤ 4 := by rw [Nat.card_Icc]; omega

/-- The Layer-1 odd-even group equivalence identifying `ChainConfig m b` with
`ProductConfig (layerOneGroupDim m b)` (`m ≥ 1`). -/
public def layerOneEquiv (m b : ℕ) (hm : 1 ≤ m) :
    ChainConfig m b ≃ ProductConfig (layerOneGroupDim m b) := by
  let encPair : Fin (2 ^ b) × Fin (2 ^ b) ≃ Fin (2 ^ b * 2 ^ b) := finProdFinEquiv
  exact
    { toFun := fun x j =>
        if h0 : j.val = 0 then
          cast (by simp [layerOneGroupDim, h0]) (x ⟨0, by omega⟩)
        else if hlast : j.val = m then
          cast (by simp [layerOneGroupDim, hlast]) (x ⟨2 * m - 1, by omega⟩)
        else
          cast (by simp [layerOneGroupDim, h0, hlast])
            (encPair (x ⟨2 * j.val - 1, by omega⟩, x ⟨2 * j.val, by omega⟩))
      invFun := fun y q =>
        if h0 : q.val = 0 then
          cast (by simp [layerOneGroupDim]) (y ⟨0, by omega⟩)
        else if hlast : q.val = 2 * m - 1 then
          cast (by simp [layerOneGroupDim]) (y ⟨m, by omega⟩)
        else if hodd : q.val % 2 = 1 then
          have hj : (q.val + 1) / 2 < m + 1 := by omega
          have hne0 : ((⟨(q.val + 1) / 2, hj⟩ : Fin (m + 1)).val) ≠ 0 := by dsimp; omega
          have hnem : ((⟨(q.val + 1) / 2, hj⟩ : Fin (m + 1)).val) ≠ m := by dsimp; omega
          (encPair.symm (cast (by simp [layerOneGroupDim, hne0, hnem]) (y ⟨(q.val + 1) / 2, hj⟩))).1
        else
          have hj : q.val / 2 < m + 1 := by omega
          have hne0 : ((⟨q.val / 2, hj⟩ : Fin (m + 1)).val) ≠ 0 := by dsimp; omega
          have hnem : ((⟨q.val / 2, hj⟩ : Fin (m + 1)).val) ≠ m := by dsimp; omega
          (encPair.symm (cast (by simp [layerOneGroupDim, hne0, hnem]) (y ⟨q.val / 2, hj⟩))).2
      left_inv := fun x => by
        funext q
        by_cases h0 : q.val = 0
        · simp only [h0, ↓reduceDIte, cast_cast, cast_eq]
          congr 1; exact Fin.ext h0.symm
        · by_cases hlast : q.val = 2 * m - 1
          · have hm0 : m ≠ 0 := by omega
            have h2m0 : 2 * m - 1 ≠ 0 := by omega
            simp only [hlast, h2m0, hm0, ↓reduceDIte, cast_cast, cast_eq]
            congr 1; exact Fin.ext hlast.symm
          · by_cases hodd : q.val % 2 = 1
            · simp only [h0, hlast, hodd, ↓reduceDIte]
              have hne0 : (q.val + 1) / 2 ≠ 0 := by omega
              have hnem : (q.val + 1) / 2 ≠ m := by omega
              simp only [hne0, hnem, ↓reduceDIte, cast_cast, cast_eq, Equiv.symm_apply_apply]
              congr 1; exact Fin.ext (by dsimp only; omega)
            · simp only [h0, hlast, hodd, ↓reduceDIte]
              have hne0 : q.val / 2 ≠ 0 := by omega
              have hnem : q.val / 2 ≠ m := by omega
              simp only [hne0, hnem, ↓reduceDIte, cast_cast, cast_eq, Equiv.symm_apply_apply]
              congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun y => by
        funext j
        by_cases h0 : j.val = 0
        · have hj : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext h0
          subst hj
          simp only [↓reduceDIte, cast_cast, cast_eq]
        · by_cases hlast : j.val = m
          · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
            subst hj
            have hm0 : m ≠ 0 := by omega
            have h2m0 : 2 * m - 1 ≠ 0 := by omega
            simp only [hm0, h2m0, ↓reduceDIte, cast_cast, cast_eq]
          · simp only [h0, hlast, ↓reduceDIte]
            have h1_0 : 2 * j.val - 1 ≠ 0 := by omega
            have h1_last : 2 * j.val - 1 ≠ 2 * m - 1 := by omega
            have h1_odd : (2 * j.val - 1) % 2 = 1 := by omega
            have h2_0 : 2 * j.val ≠ 0 := by omega
            have h2_last : 2 * j.val ≠ 2 * m - 1 := by omega
            have h2_odd : (2 * j.val) % 2 ≠ 1 := by omega
            have hdiv1 : (2 * j.val - 1 + 1) / 2 = j.val := by omega
            have hdiv2 : (2 * j.val) / 2 = j.val := by omega
            simp only [h1_0, h1_last, h1_odd, h2_0, h2_last, h2_odd, ↓reduceDIte]
            have hf1 : (⟨(2 * j.val - 1 + 1) / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext hdiv1
            have hf2 : (⟨(2 * j.val) / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext hdiv2
            have hdim : layerOneGroupDim m b j = 2 ^ b * 2 ^ b := by
              simp [layerOneGroupDim, h0, hlast]
            have hcast_eq : ∀ (k : Fin (m + 1)) (_hk : k = j)
                (h1 : Fin (layerOneGroupDim m b k) = Fin (2 ^ b * 2 ^ b))
                (h2 : Fin (layerOneGroupDim m b j) = Fin (2 ^ b * 2 ^ b)),
                cast h1 (y k) = cast h2 (y j) := by
              rintro _ rfl _ _; rfl
            rw [hcast_eq _ hf1 _ (by rw [hdim]), hcast_eq _ hf2 _ (by rw [hdim]),
              Prod.mk.eta, Equiv.apply_symm_apply, cast_cast, cast_eq] }

/-- Key locality fact: conjugating an operator `A` supported on blocks covered by a union `P` of
Layer-2 even-odd pairs `{2p, 2p+1}` by `Ũ = ⨂_{p : Fin m} U2 p` preserves support inside `S(P)`! -/
private theorem actsOnBlockSet_conj_layerTwo {m b : ℕ}
    (U2 : Fin m → PairUnitary b) (P : Finset (Fin m))
    (A : Matrix (ChainConfig m b) (ChainConfig m b) ℂ)
    (hA : ActsOnBlockSet (Finset.univ.filter fun q : Fin (2 * m) => (⟨q.val / 2, by omega⟩ : Fin m) ∈ P) A) :
    ActsOnBlockSet
      (Finset.univ.filter fun q : Fin (2 * m) => (⟨q.val / 2, by omega⟩ : Fin m) ∈ P)
      (layerTwoUnitaryMat U2 * A * (layerTwoUnitaryMat U2)ᴴ) := by
  set S : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun q : Fin (2 * m) => (⟨q.val / 2, by omega⟩ : Fin m) ∈ P
  let e := chainPairEquiv m b
  -- For any `x, y`, compute `(Ũ A Ũᴴ) x y` explicitly by factoring the off-`P` unitaries!
  have hformula : ∀ x y : ChainConfig m b,
      (layerTwoUnitaryMat U2 * A * (layerTwoUnitaryMat U2)ᴴ) x y =
      (if ∀ q ∉ S, x q = y q then (1 : ℂ) else 0) *
      ∑ z₁ ∈ Finset.univ.filter (fun z : ChainConfig m b => ∀ q ∉ S, z q = x q),
      ∑ z₂ ∈ Finset.univ.filter (fun z : ChainConfig m b => ∀ q ∉ S, z q = x q),
        (∏ p ∈ P, (U2 p).1 (e x p) (e z₁ p)) * A z₁ z₂ *
          (∏ p ∈ P, star ((U2 p).1 (e y p) (e z₂ p))) := by
    intro x y
    -- Expand `(Ũ * A * Ũᴴ) x y = ∑ z₁, ∑ z₂, Ũ x z₁ * A z₁ z₂ * star (Ũ y z₂)`.
    have hexp : (layerTwoUnitaryMat U2 * A * (layerTwoUnitaryMat U2)ᴴ) x y =
        ∑ z₁ : ChainConfig m b, ∑ z₂ : ChainConfig m b,
          (∏ p : Fin m, (U2 p).1 (e x p) (e z₁ p)) * A z₁ z₂ *
          (∏ p : Fin m, star ((U2 p).1 (e y p) (e z₂ p))) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, layerTwoUnitaryMat, Matrix.of_apply,
        star_prod, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => rfl
    -- Using `hA.1`, terms with `∃ q ∉ S, z₁ q ≠ z₂ q` vanish, so `e z₁ p = e z₂ p` for all `p ∉ P`!
    -- Split `ChainConfig m b` into `P`-part (`inP : P → Pair`) and off-`P`-part (`outP : {p // p ∉ P} → Pair`)!
    let Pair := Fin (2 ^ b) × Fin (2 ^ b)
    let split : (Fin m → Pair) ≃ ((p : {p : Fin m // p ∈ P}) → Pair) × ((p : {p : Fin m // p ∉ P}) → Pair) :=
      { toFun := fun f => (fun p => f p.1, fun p => f p.1)
        invFun := fun fg p => if hp : p ∈ P then fg.1 ⟨p, hp⟩ else fg.2 ⟨p, hp⟩
        left_inv := fun f => by funext p; by_cases hp : p ∈ P <;> simp [hp]
        right_inv := fun ⟨f, g⟩ => Prod.ext (by funext ⟨p, hp⟩; simp [hp]) (by funext ⟨p, hp⟩; simp [hp]) }
    let E : ChainConfig m b ≃ ((p : {p : Fin m // p ∈ P}) → Pair) × ((p : {p : Fin m // p ∉ P}) → Pair) :=
      e.trans split
    have hE_out : ∀ z₁ z₂ : ChainConfig m b, (∀ q ∉ S, z₁ q = z₂ q) ↔ (E z₁).2 = (E z₂).2 := by
      intro z₁ z₂
      constructor
      · intro h
        funext ⟨p, hp⟩
        apply Prod.ext
        · exact h ⟨2 * p.val, by omega⟩ (by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have : (⟨(2 * p.val) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
            rwa [this])
        · exact h ⟨2 * p.val + 1, by omega⟩ (by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have : (⟨(2 * p.val + 1) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
            rwa [this])
      · intro h q hq
        have hp_not : (⟨q.val / 2, by omega⟩ : Fin m) ∉ P := by
          simpa [S] using hq
        have hpair := congrFun h ⟨⟨q.val / 2, by omega⟩, hp_not⟩
        by_cases heven : q.val % 2 = 0
        · have h1 := congrArg Prod.fst hpair
          have hqeq : (⟨2 * (q.val / 2), by omega⟩ : Fin (2 * m)) = q := Fin.ext (by dsimp only; omega)
          simpa [E, e, split, chainPairEquiv, hqeq] using h1
        · have h2 := congrArg Prod.snd hpair
          have hqeq : (⟨2 * (q.val / 2) + 1, by omega⟩ : Fin (2 * m)) = q := Fin.ext (by dsimp only; omega)
          simpa [E, e, split, chainPairEquiv, hqeq] using h2
    have hE_in : ∀ z₁ z₂ : ChainConfig m b, (∀ q ∈ S, z₁ q = z₂ q) ↔ (E z₁).1 = (E z₂).1 := by
      intro z₁ z₂
      constructor
      · intro h
        funext ⟨p, hp⟩
        apply Prod.ext
        · exact h ⟨2 * p.val, by omega⟩ (by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have : (⟨(2 * p.val) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
            rwa [this])
        · exact h ⟨2 * p.val + 1, by omega⟩ (by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have : (⟨(2 * p.val + 1) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
            rwa [this])
      · intro h q hq
        have hp_in : (⟨q.val / 2, by omega⟩ : Fin m) ∈ P := by
          simpa [S] using hq
        have hpair := congrFun h ⟨⟨q.val / 2, by omega⟩, hp_in⟩
        by_cases heven : q.val % 2 = 0
        · have h1 := congrArg Prod.fst hpair
          have hqeq : (⟨2 * (q.val / 2), by omega⟩ : Fin (2 * m)) = q := Fin.ext (by dsimp only; omega)
          simpa [E, e, split, chainPairEquiv, hqeq] using h1
        · have h2 := congrArg Prod.snd hpair
          have hqeq : (⟨2 * (q.val / 2) + 1, by omega⟩ : Fin (2 * m)) = q := Fin.ext (by dsimp only; omega)
          simpa [E, e, split, chainPairEquiv, hqeq] using h2
    -- Rewrite `hexp` via `E` and collapse off-`P` sum by unitarity of `U2 p` (`p ∉ P`).
    rw [hexp]
    have hreidx :=
      (Fintype.sum_equiv E
        (fun z₁ => ∑ z₂ : ChainConfig m b,
          (∏ p : Fin m, (U2 p : Matrix _ _ ℂ) (e x p) (e z₁ p)) * A z₁ z₂ *
          (∏ p : Fin m, star ((U2 p : Matrix _ _ ℂ) (e y p) (e z₂ p))))
        (fun fg₁ => ∑ fg₂,
          (∏ p : Fin m, (U2 p : Matrix _ _ ℂ) (e x p) (e (E.symm fg₁) p)) * A (E.symm fg₁) (E.symm fg₂) *
          (∏ p : Fin m, star ((U2 p : Matrix _ _ ℂ) (e y p) (e (E.symm fg₂) p))))
        (fun z₁ => by
          rw [Equiv.symm_apply_apply]
          exact Fintype.sum_equiv E _ _ fun z₂ => by rw [Equiv.symm_apply_apply]))
    rw [hreidx]
    simp only [Fintype.sum_prod_type]
    -- Inside the sum over `(f₁, g₁)` and `(f₂, g₂)`, whenever `g₁ ≠ g₂`, `A (E.symm (f₁, g₁)) (E.symm (f₂, g₂)) = 0`!
    have hzero_off : ∀ f₁ g₁ f₂ g₂, g₁ ≠ g₂ → A (E.symm (f₁, g₁)) (E.symm (f₂, g₂)) = 0 := by
      intro f₁ g₁ f₂ g₂ hne
      apply hA.1
      by_contra hall
      push Not at hall
      have heq := (hE_out (E.symm (f₁, g₁)) (E.symm (f₂, g₂))).mp hall
      simp only [Equiv.apply_symm_apply] at heq
      exact hne heq
    have hcollapse : ∀ f₁ g₁ f₂,
        (∑ g₂,
          (∏ p : Fin m, (U2 p : Matrix _ _ ℂ) (e x p) (e (E.symm (f₁, g₁)) p)) *
            A (E.symm (f₁, g₁)) (E.symm (f₂, g₂)) *
            (∏ p : Fin m, star ((U2 p : Matrix _ _ ℂ) (e y p) (e (E.symm (f₂, g₂)) p)))) =
        (∏ p : Fin m, (U2 p : Matrix _ _ ℂ) (e x p) (e (E.symm (f₁, g₁)) p)) *
          A (E.symm (f₁, g₁)) (E.symm (f₂, g₁)) *
          (∏ p : Fin m, star ((U2 p : Matrix _ _ ℂ) (e y p) (e (E.symm (f₂, g₁)) p))) := by
      intro f₁ g₁ f₂
      rw [Finset.sum_eq_single g₁]
      · intro g₂ _ hne; rw [hzero_off f₁ g₁ f₂ g₂ (Ne.symm hne), mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ g₁)).elim
    simp_rw [hcollapse]
    -- `A (E.symm (f₁, g₁)) (E.symm (f₂, g₁))` is independent of `g₁` by `hA.2`!
    have hA_indep : ∀ f₁ f₂ g₁,
        A (E.symm (f₁, g₁)) (E.symm (f₂, g₁)) = A (E.symm (f₁, (E x).2)) (E.symm (f₂, (E x).2)) := by
      intro f₁ f₂ g₁
      symm
      refine hA.2 _ _ _ _ ?_ ?_ ?_
      · intro q hq
        have h1 : (E (E.symm (f₁, (E x).2))).1 = (E (E.symm (f₁, g₁))).1 := by simp
        have h2 : (E (E.symm (f₂, (E x).2))).1 = (E (E.symm (f₂, g₁))).1 := by simp
        exact ⟨(hE_in _ _).mpr h1 q hq, (hE_in _ _).mpr h2 q hq⟩
      · exact (hE_out _ _).mpr (by simp)
      · exact (hE_out _ _).mpr (by simp)
    simp_rw [hA_indep]
    -- Split `∏ p : Fin m` into `P` and `Pᶜ`, factoring out the `g₁` sum!
    have hsplit_term : ∀ f₁ g₁ f₂,
        (∏ p : Fin m, (U2 p).1 (e x p) (e (E.symm (f₁, g₁)) p)) *
          A (E.symm (f₁, (E x).2)) (E.symm (f₂, (E x).2)) *
          (∏ p : Fin m, star ((U2 p).1 (e y p) (e (E.symm (f₂, g₁)) p))) =
        ((∏ p : {p : Fin m // p ∉ P},
            (U2 p.1).1 (e x p.1) (g₁ p) * star ((U2 p.1).1 (e y p.1) (g₁ p)))) *
        ((∏ p ∈ P, (U2 p).1 (e x p) (e (E.symm (f₁, (E x).2)) p)) *
          A (E.symm (f₁, (E x).2)) (E.symm (f₂, (E x).2)) *
          (∏ p ∈ P, star ((U2 p).1 (e y p) (e (E.symm (f₂, (E x).2)) p)))) := by
      intro f₁ g₁ f₂
      have he1 : ∀ p ∈ P, (U2 p).1 (e x p) (e (E.symm (f₁, g₁)) p) =
          (U2 p).1 (e x p) (e (E.symm (f₁, (E x).2)) p) := fun p hp => by
        simp [E, split, hp]
      have he2 : ∀ p ∈ P, star ((U2 p).1 (e y p) (e (E.symm (f₂, g₁)) p)) =
          star ((U2 p).1 (e y p) (e (E.symm (f₂, (E x).2)) p)) := fun p hp => by
        simp [E, split, hp]
      have ho1 : ∀ p : {p : Fin m // p ∉ P}, e (E.symm (f₁, g₁)) p.1 = g₁ p := fun ⟨p, hp⟩ => by
        simp [E, split, hp]
      have ho2 : ∀ p : {p : Fin m // p ∉ P}, e (E.symm (f₂, g₁)) p.1 = g₁ p := fun ⟨p, hp⟩ => by
        simp [E, split, hp]
      rw [← Finset.prod_mul_prod_compl P (fun p => (U2 p).1 (e x p) (e (E.symm (f₁, g₁)) p))]
      rw [← Finset.prod_mul_prod_compl P (fun p => star ((U2 p).1 (e y p) (e (E.symm (f₂, g₁)) p)))]
      rw [Finset.prod_congr rfl he1, Finset.prod_congr rfl he2]
      have hc1 : (∏ p ∈ Pᶜ, (U2 p).1 (e x p) (e (E.symm (f₁, g₁)) p)) =
          ∏ p : {p : Fin m // p ∉ P}, (U2 p.1).1 (e x p.1) (g₁ p) := by
        refine Finset.prod_bij (fun p hp => ⟨p, Finset.mem_compl.mp hp⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨p, hp⟩ _ => ⟨p, Finset.mem_compl.mpr hp, rfl⟩)
          (fun p hp => by rw [ho1 ⟨p, Finset.mem_compl.mp hp⟩])
      have hc2 : (∏ p ∈ Pᶜ, star ((U2 p).1 (e y p) (e (E.symm (f₂, g₁)) p))) =
          ∏ p : {p : Fin m // p ∉ P}, star ((U2 p.1).1 (e y p.1) (g₁ p)) := by
        refine Finset.prod_bij (fun p hp => ⟨p, Finset.mem_compl.mp hp⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨p, hp⟩ _ => ⟨p, Finset.mem_compl.mpr hp, rfl⟩)
          (fun p hp => by rw [ho2 ⟨p, Finset.mem_compl.mp hp⟩])
      rw [hc1, hc2, Finset.prod_mul_distrib]
      ring
    simp_rw [hsplit_term]
    -- Factor out the `g₁` sum!
    have houter :
        (∑ f₁ : (p : {p : Fin m // p ∈ P}) → Pair,
          ∑ g₁ : (p : {p : Fin m // p ∉ P}) → Pair,
          ∑ f₂ : (p : {p : Fin m // p ∈ P}) → Pair,
          (∏ p : {p : Fin m // p ∉ P},
            (U2 p.1).1 (e x p.1) (g₁ p) * star ((U2 p.1).1 (e y p.1) (g₁ p))) *
          ((∏ p ∈ P, (U2 p).1 (e x p) (e (E.symm (f₁, (E x).2)) p)) *
            A (E.symm (f₁, (E x).2)) (E.symm (f₂, (E x).2)) *
            (∏ p ∈ P, star ((U2 p).1 (e y p) (e (E.symm (f₂, (E x).2)) p))))) =
        (∑ g₁ : (p : {p : Fin m // p ∉ P}) → Pair,
          ∏ p : {p : Fin m // p ∉ P},
            (U2 p.1).1 (e x p.1) (g₁ p) * star ((U2 p.1).1 (e y p.1) (g₁ p))) *
        (∑ f₁ : (p : {p : Fin m // p ∈ P}) → Pair,
          ∑ f₂ : (p : {p : Fin m // p ∈ P}) → Pair,
          (∏ p ∈ P, (U2 p).1 (e x p) (e (E.symm (f₁, (E x).2)) p)) *
            A (E.symm (f₁, (E x).2)) (E.symm (f₂, (E x).2)) *
            (∏ p ∈ P, star ((U2 p).1 (e y p) (e (E.symm (f₂, (E x).2)) p)))) := by
      let F : ((p : {p : Fin m // p ∉ P}) → Pair) → ℂ := fun g₁ =>
        ∏ p : {p : Fin m // p ∉ P},
          (U2 p.1).1 (e x p.1) (g₁ p) * star ((U2 p.1).1 (e y p.1) (g₁ p))
      let G : ((p : {p : Fin m // p ∈ P}) → Pair) → ((p : {p : Fin m // p ∈ P}) → Pair) → ℂ :=
        fun f₁ f₂ =>
          (∏ p ∈ P, (U2 p).1 (e x p) (e (E.symm (f₁, (E x).2)) p)) *
            A (E.symm (f₁, (E x).2)) (E.symm (f₂, (E x).2)) *
            (∏ p ∈ P, star ((U2 p).1 (e y p) (e (E.symm (f₂, (E x).2)) p)))
      change (∑ f₁, ∑ g₁, ∑ f₂, F g₁ * G f₁ f₂) = (∑ g₁, F g₁) * (∑ f₁, ∑ f₂, G f₁ f₂)
      calc
        ∑ f₁, ∑ g₁, ∑ f₂, F g₁ * G f₁ f₂
          = ∑ g₁, ∑ f₁, ∑ f₂, F g₁ * G f₁ f₂ := Finset.sum_comm
        _ = ∑ g₁, F g₁ * ∑ f₁, ∑ f₂, G f₁ f₂ := by
              refine Finset.sum_congr rfl fun g₁ _ => ?_
              simp_rw [← Finset.mul_sum]
        _ = (∑ g₁, F g₁) * ∑ f₁, ∑ f₂, G f₁ f₂ := (Finset.sum_mul _ _ _).symm
    rw [houter]
    -- Evaluate the `g₁` sum = `if ∀ q ∉ S, x q = y q then 1 else 0` by unitarity of `U2 p`!
    have hg_sum :
        (∑ g₁ : (p : {p : Fin m // p ∉ P}) → Pair,
          ∏ p : {p : Fin m // p ∉ P},
            (U2 p.1).1 (e x p.1) (g₁ p) * star ((U2 p.1).1 (e y p.1) (g₁ p))) =
        if ∀ q ∉ S, x q = y q then (1 : ℂ) else 0 := by
      rw [← Fintype.prod_sum fun (p : {p : Fin m // p ∉ P}) (k : Pair) =>
        (U2 p.1).1 (e x p.1) k * star ((U2 p.1).1 (e y p.1) k)]
      have hfac : ∀ p : {p : Fin m // p ∉ P},
          (∑ k : Pair, (U2 p.1 : Matrix _ _ ℂ) (e x p.1) k * star ((U2 p.1 : Matrix _ _ ℂ) (e y p.1) k)) =
          if e x p.1 = e y p.1 then (1 : ℂ) else 0 := by
        intro p
        have hu := congrFun (congrFun (Unitary.coe_mul_star_self (U2 p.1)) (e x p.1)) (e y p.1)
        simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] using hu
      simp_rw [hfac]
      by_cases hall : ∀ q ∉ S, x q = y q
      · split_ifs
        have hout := (hE_out x y).mp hall
        exact Finset.prod_eq_one fun p _ => by
          have := congrFun hout p
          simpa [E, split] using this
      · split_ifs
        have hne : (E x).2 ≠ (E y).2 := fun h => hall ((hE_out x y).mpr h)
        have hex : ∃ p : {p : Fin m // p ∉ P}, e x p.1 ≠ e y p.1 := by
          by_contra h
          push Not at h
          exact hne (funext fun p => by simpa [E, split] using h p)
        rcases hex with ⟨p₀, hp₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])
    rw [hg_sum]
    congr 1
    -- Re-index `f₁, f₂` back to `Finset.univ.filter (fun z => ∀ q ∉ S, z q = x q)`.
    have hbij : ∀ F : ChainConfig m b → ℂ,
        (∑ f₁ : (p : {p : Fin m // p ∈ P}) → Pair, F (E.symm (f₁, (E x).2))) =
        ∑ z ∈ Finset.univ.filter (fun z : ChainConfig m b => ∀ q ∉ S, z q = x q), F z := by
      intro F
      refine Finset.sum_bij (fun f₁ _ => E.symm (f₁, (E x).2)) ?_ ?_ ?_ ?_
      · intro f₁ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (hE_out _ _).mpr (by simp)
      · intro a _ b _ h
        have h1 := congrArg (fun z => (E z).1) h
        simpa using h1
      · intro z hz
        have hzo : (E z).2 = (E x).2 := (hE_out z x).mp (Finset.mem_filter.mp hz).2
        refine ⟨(E z).1, Finset.mem_univ _, ?_⟩
        rw [← hzo]; exact E.symm_apply_apply z
      · intro _ _; rfl
    rw [hbij fun z₁ => ∑ f₂ : (p : {p : Fin m // p ∈ P}) → Pair,
      (∏ p ∈ P, (U2 p).1 (e x p) (e z₁ p)) * A z₁ (E.symm (f₂, (E x).2)) *
        (∏ p ∈ P, star ((U2 p).1 (e y p) (e (E.symm (f₂, (E x).2)) p)))]
    refine Finset.sum_congr rfl fun z₁ _ => hbij fun z₂ =>
      (∏ p ∈ P, (U2 p).1 (e x p) (e z₁ p)) * A z₁ z₂ *
        (∏ p ∈ P, star ((U2 p).1 (e y p) (e z₂ p)))
  -- Now both properties of `ActsOnBlockSet` follow immediately from `hformula`!
  refine ⟨?_, ?_⟩
  · intro x y ⟨q, hq, hxy⟩
    rw [hformula x y]
    have hnot : ¬ ∀ q' ∉ S, x q' = y q' := fun h => hxy (h q hq)
    simp [hnot]
  · intro x y x' y' hin hout hout'
    rw [hformula x' y', hformula x y]
    have h1 : (if ∀ q ∉ S, x' q = y' q then (1 : ℂ) else 0) = 1 := by split_ifs; rfl
    have h2 : (if ∀ q ∉ S, x q = y q then (1 : ℂ) else 0) = 1 := by split_ifs; rfl
    rw [h1, h2, one_mul, one_mul]
    -- Map `z₁` (agreeing with `x` outside `S`) to `z₁'` (agreeing with `x'` outside `S` and `z₁` inside `S`).
    let shift : ChainConfig m b → ChainConfig m b := fun z q => if q ∈ S then z q else x' q
    have hshift_eq_e : ∀ z : ChainConfig m b, ∀ p ∈ P, e (shift z) p = e z p := by
      intro z p hp
      have h0 : (⟨2 * p.val, by omega⟩ : Fin (2 * m)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨(2 * p.val) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
        rwa [this]
      have h1 : (⟨2 * p.val + 1, by omega⟩ : Fin (2 * m)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨(2 * p.val + 1) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
        rwa [this]
      simp [e, chainPairEquiv, shift, h0, h1]
    have hx_e : ∀ p ∈ P, e x' p = e x p := by
      intro p hp
      have h0 : (⟨2 * p.val, by omega⟩ : Fin (2 * m)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨(2 * p.val) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
        rwa [this]
      have h1 : (⟨2 * p.val + 1, by omega⟩ : Fin (2 * m)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨(2 * p.val + 1) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
        rwa [this]
      exact Prod.ext (hin _ h0).1 (hin _ h1).1
    have hy_e : ∀ p ∈ P, e y' p = e y p := by
      intro p hp
      have h0 : (⟨2 * p.val, by omega⟩ : Fin (2 * m)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨(2 * p.val) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
        rwa [this]
      have h1 : (⟨2 * p.val + 1, by omega⟩ : Fin (2 * m)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨(2 * p.val + 1) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp only; omega)
        rwa [this]
      exact Prod.ext (hin _ h0).2 (hin _ h1).2
    symm
    refine Finset.sum_bij (fun z₁ _ => shift z₁) ?_ ?_ ?_ ?_
    · intro z₁ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => by simp [shift, hq]⟩
    · intro a ha b hb h
      funext q
      by_cases hq : q ∈ S
      · have := congrFun h q; simpa [shift, hq] using this
      · rw [(Finset.mem_filter.mp ha).2 q hq, (Finset.mem_filter.mp hb).2 q hq]
    · intro z' hz'
      refine ⟨fun q => if q ∈ S then z' q else x q,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => by simp [hq]⟩, ?_⟩
      funext q
      by_cases hq : q ∈ S
      · simp [shift, hq]
      · simp [shift, hq, (Finset.mem_filter.mp hz').2 q hq]
    · intro z₁ hz₁
      refine Finset.sum_bij (fun z₂ _ => shift z₂) ?_ ?_ ?_ ?_
      · intro z₂ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => by simp [shift, hq]⟩
      · intro a ha b hb h
        funext q
        by_cases hq : q ∈ S
        · have := congrFun h q; simpa [shift, hq] using this
        · rw [(Finset.mem_filter.mp ha).2 q hq, (Finset.mem_filter.mp hb).2 q hq]
      · intro z' hz'
        refine ⟨fun q => if q ∈ S then z' q else x q,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => by simp [hq]⟩, ?_⟩
        funext q
        by_cases hq : q ∈ S
        · simp [shift, hq]
        · simp [shift, hq, (Finset.mem_filter.mp hz').2 q hq]
      · intro z₂ hz₂
        have hAeq : A (shift z₁) (shift z₂) = A z₁ z₂ :=
          hA.2 z₁ z₂ (shift z₁) (shift z₂) (fun q hq => by simp [shift, hq])
            (fun q hq => by rw [(Finset.mem_filter.mp hz₁).2 q hq, (Finset.mem_filter.mp hz₂).2 q hq])
            (fun q hq => by simp [shift, hq])
        rw [hAeq]
        congr 1
        · congr 1
          exact Finset.prod_congr rfl fun p hp => by rw [hx_e p hp, hshift_eq_e z₁ p hp]
        · exact Finset.prod_congr rfl fun p hp => by rw [hy_e p hp, hshift_eq_e z₂ p hp]

/-- Pull back a `ProductConfig (layerOneGroupDim m b)` operator to `ChainConfig m b`. -/
public def reindexToChain {m b : ℕ} (hm : 1 ≤ m)
    (M : Matrix (ProductConfig (layerOneGroupDim m b)) (ProductConfig (layerOneGroupDim m b)) ℂ) :
    Matrix (ChainConfig m b) (ChainConfig m b) ℂ :=
  Matrix.of fun x y => M (layerOneEquiv m b hm x) (layerOneEquiv m b hm y)

private theorem reindexToChain_mul {m b : ℕ} (hm : 1 ≤ m)
    (A B : Matrix (ProductConfig (layerOneGroupDim m b)) (ProductConfig (layerOneGroupDim m b)) ℂ) :
    reindexToChain hm (A * B) = reindexToChain hm A * reindexToChain hm B := by
  ext x y
  simp only [reindexToChain, Matrix.mul_apply, Matrix.of_apply]
  exact (Fintype.sum_equiv (layerOneEquiv m b hm) _ _ fun _ => rfl).symm

private theorem reindexToChain_conjTranspose {m b : ℕ} (hm : 1 ≤ m)
    (A : Matrix (ProductConfig (layerOneGroupDim m b)) (ProductConfig (layerOneGroupDim m b)) ℂ) :
    reindexToChain hm Aᴴ = (reindexToChain hm A)ᴴ := by
  ext x y; simp [reindexToChain]

private theorem reindexToChain_one {m b : ℕ} (hm : 1 ≤ m) :
    reindexToChain hm (1 : Matrix (ProductConfig (layerOneGroupDim m b)) _ ℂ) = 1 := by
  ext x y
  simp [reindexToChain, Matrix.one_apply, (layerOneEquiv m b hm).injective.eq_iff]

/-- **Theorem 6 (Supplement VIII.D, p. 28, Eqs. (99)–(105), closing `c001`)**:
Consider a linear chain of `N = m * Ω` qubits (`Ω = 2 * b`, `2 * m` blocks of `b ≥ 1` qubits, `m ≥ 1`),
an intermediate Layer-1 staggered product state `|φ⟩ = |φ_0⟩ ⊗ |φ_{1,2}⟩ ⊗ … ⊗ |φ_{2m-1}⟩`
(encoded as the `0`-th column of local Layer-1 unitaries `W_j`), and a Layer-2 disjoint block-pair
unitary `Ũ = U_{0,1} ⊗ U_{2,3} ⊗ … ⊗ U_{2m-2, 2m-1}` yielding the two-layer approximate quench state
`|ψ'⟩ = Ũ |φ⟩`.
Then the explicitly constructed parent Hamiltonian `G = ∑_{j=0}^m g_j` (`g_j = Ũ f_j Ũ†`) satisfies:
1. `G` is Hermitian (`hG : G.IsHermitian`) with exact ground state `|ψ'⟩` (`G |ψ'⟩ = 0`) and
   unique zero eigenvalue (`G |v⟩ = 0 → ∃ c, v = c • |ψ'⟩`).
2. There is a ground eigenindex `g₀` with `hG.eigenvalues g₀ = 0`, `groundProjector hG g₀ = |ψ'⟩⟨ψ'|`,
   and **unit spectral gap** `∀ i ≠ g₀, 1 ≤ hG.eigenvalues i`.
3. **Exact largest eigenvalue / operator norm**: `‖G‖ ≤ (N : ℝ) / Ω + 1` (and `(N : ℝ) / Ω + 1 = m + 1`
   is attained as an eigenvalue of `G`, along with every integer `0, 1, …, m + 1`).
4. **Exact `2 Ω`-qubit locality**: EVERY summand `g_j` acts strictly on the contiguous block interval
   `localTermBlockSupport j` of at most `4` blocks, hence on at most `4 * b = 2 * Ω` consecutive qubits! -/
public theorem theorem6_local_quench_parent_hamiltonian
    {m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (W : (j : Fin (m + 1)) → Matrix.unitaryGroup (Fin (layerOneGroupDim m b j)) ℂ)
    (U2 : Fin m → PairUnitary b) :
    let Ω : ℕ := 2 * b
    let N : ℕ := m * Ω
    let hd0 : ∀ j : Fin (m + 1), 0 < layerOneGroupDim m b j := fun j => by
      unfold layerOneGroupDim
      split_ifs <;> positivity
    let φ : (j : Fin (m + 1)) → Fin (layerOneGroupDim m b j) → ℂ :=
      fun j k => (W j).1 k ⟨0, hd0 j⟩
    let Utilde := layerTwoUnitaryMat U2
    let ψ' : ChainConfig m b → ℂ := Utilde *ᵥ (fun x => productStateVec φ (layerOneEquiv m b hm x))
    let g : Fin (m + 1) → Matrix (ChainConfig m b) (ChainConfig m b) ℂ :=
      fun j => Utilde * reindexToChain hm (singleBlockProjector φ j) * Utildeᴴ
    let G : Matrix (ChainConfig m b) (ChainConfig m b) ℂ := ∑ j : Fin (m + 1), g j
    ∃ (hG : G.IsHermitian) (g₀ : ChainConfig m b),
      hG.eigenvalues g₀ = 0 ∧
      (∀ i : ChainConfig m b, i ≠ g₀ → 1 ≤ hG.eigenvalues i) ∧
      groundProjector hG g₀ = ketBra ψ' ψ' ∧
      (G *ᵥ ψ' = 0) ∧
      (∀ v : ChainConfig m b → ℂ, G *ᵥ v = 0 → ∃ c : ℂ, v = c • ψ') ∧
      ‖G‖ ≤ (N : ℝ) / (Ω : ℝ) + 1 ∧
      (∀ k : ℕ, k ≤ m + 1 → ∃ v : ChainConfig m b → ℂ, v ≠ 0 ∧ G *ᵥ v = (k : ℂ) • v) ∧
      (∀ j : Fin (m + 1),
        ActsOnBlockSet (localTermBlockSupport j) (g j) ∧
        (localTermBlockSupport j).card * b ≤ 2 * Ω) := by
  intro Ω N hd0 φ Utilde ψ' g G
  have hd2 : ∀ j : Fin (m + 1), 2 ≤ layerOneGroupDim m b j := fun j => by
    unfold layerOneGroupDim
    have h2b : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    split_ifs
    · exact h2b
    · nlinarith
  rcases lemma4_product_parent_hamiltonian hd2 W with
    ⟨_, hF_diag, hF_zero, hF_uniq, _, hF_eigs⟩
  let e := layerOneEquiv m b hm
  let U1 : Matrix (ChainConfig m b) (ChainConfig m b) ℂ := reindexToChain hm (kronUnitaryMat W)
  have hU1_ms : U1 * U1ᴴ = 1 := by
    dsimp only [U1]
    rw [← reindexToChain_conjTranspose, ← reindexToChain_mul, kronUnitary_mul_star, reindexToChain_one]
  have hU1_sm : U1ᴴ * U1 = 1 := by
    dsimp only [U1]
    rw [← reindexToChain_conjTranspose, ← reindexToChain_mul, kronUnitary_star_mul, reindexToChain_one]
  have hUt_ms : Utilde * Utildeᴴ = 1 := layerTwoUnitary_mul_star U2
  have hUt_sm : Utildeᴴ * Utilde = 1 := layerTwoUnitary_star_mul U2
  let Vmat : Matrix (ChainConfig m b) (ChainConfig m b) ℂ := Utilde * U1
  have hV_ms : Vmat * Vmatᴴ = 1 := by
    dsimp only [Vmat]
    rw [Matrix.conjTranspose_mul]
    calc
      Utilde * U1 * (U1ᴴ * Utildeᴴ) = Utilde * (U1 * U1ᴴ) * Utildeᴴ := by simp only [Matrix.mul_assoc]
      _ = Utilde * Utildeᴴ := by rw [hU1_ms, Matrix.mul_one]
      _ = 1 := hUt_ms
  have hV_sm : Vmatᴴ * Vmat = 1 := by
    dsimp only [Vmat]
    rw [Matrix.conjTranspose_mul]
    calc
      U1ᴴ * Utildeᴴ * (Utilde * U1) = U1ᴴ * (Utildeᴴ * Utilde) * U1 := by simp only [Matrix.mul_assoc]
      _ = U1ᴴ * U1 := by rw [hUt_sm, Matrix.mul_one]
      _ = 1 := hU1_sm
  let Vgrp : Matrix.unitaryGroup (ChainConfig m b) ℂ := ⟨Vmat, hV_sm, hV_ms⟩
  have hG_eq_conj : G = Utilde * reindexToChain hm (productParentHam φ) * Utildeᴴ := by
    dsimp only [G, g]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    congr 2
    ext x y; simp [reindexToChain, productParentHam, Matrix.sum_apply]
  let lam : ChainConfig m b → ℝ := fun x => (configWeight hd0 (e x) : ℝ)
  have hG_diag : G = Vmat * Matrix.diagonal (fun x => (lam x : ℂ)) * Vmatᴴ := by
    have hF_re : reindexToChain hm (productParentHam φ) =
        U1 * Matrix.diagonal (fun x => (lam x : ℂ)) * U1ᴴ := by
      have h1 : U1ᴴ * reindexToChain hm (productParentHam φ) * U1 =
          Matrix.diagonal (fun x => (lam x : ℂ)) := by
        dsimp only [U1]
        rw [← reindexToChain_conjTranspose, ← reindexToChain_mul, ← reindexToChain_mul, hF_diag]
        ext x y
        simp only [reindexToChain, Matrix.of_apply, Matrix.diagonal_apply, lam]
        by_cases hxy : x = y
        · subst hxy; simp [e, configWeight]
        · have hne : layerOneEquiv m b hm x ≠ layerOneEquiv m b hm y :=
            fun h => hxy ((layerOneEquiv m b hm).injective h)
          simp [hxy, hne]
      rw [← h1]
      calc
        reindexToChain hm (productParentHam φ)
          = 1 * reindexToChain hm (productParentHam φ) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (U1 * U1ᴴ) * reindexToChain hm (productParentHam φ) * (U1 * U1ᴴ) := by rw [hU1_ms]
        _ = U1 * (U1ᴴ * reindexToChain hm (productParentHam φ) * U1) * U1ᴴ := by simp only [Matrix.mul_assoc]
    rw [hG_eq_conj, hF_re]
    dsimp only [Vmat]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian, hG_diag]
    have hD : (Matrix.diagonal (fun x => (lam x : ℂ)))ᴴ = Matrix.diagonal (fun x => (lam x : ℂ)) := by
      ext x y; by_cases h : x = y <;> simp [h, eq_comm]
    calc
      (Vmat * Matrix.diagonal (fun x => (lam x : ℂ)) * Vmatᴴ)ᴴ
        = Vmatᴴᴴ * (Vmat * Matrix.diagonal (fun x => (lam x : ℂ)))ᴴ := Matrix.conjTranspose_mul _ _
      _ = Vmat * ((Matrix.diagonal (fun x => (lam x : ℂ)))ᴴ * Vmatᴴ) := by
            rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
      _ = Vmat * Matrix.diagonal (fun x => (lam x : ℂ)) * Vmatᴴ := by
            rw [hD]; simp only [Vmat, Matrix.mul_assoc]
  -- Exact `ψ'` action and uniqueness of zero kernel.
  let φ_chain : ChainConfig m b → ℂ := fun x => productStateVec φ (e x)
  have hF_chain_zero : reindexToChain hm (productParentHam φ) *ᵥ φ_chain = 0 := by
    funext x
    have h1 : (reindexToChain hm (productParentHam φ) *ᵥ φ_chain) x =
        (productParentHam φ *ᵥ productStateVec φ) (e x) := by
      simp only [reindexToChain, Matrix.mulVec, dotProduct, Matrix.of_apply, φ_chain]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [h1, hF_zero]; rfl
  have hGψ' : G *ᵥ ψ' = 0 := by
    rw [hG_eq_conj]
    dsimp only [ψ']
    rw [Matrix.mulVec_mulVec]
    have h1 : Utilde * reindexToChain hm (productParentHam φ) * Utildeᴴ * Utilde =
        Utilde * reindexToChain hm (productParentHam φ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hUt_sm, Matrix.mul_one]
    rw [h1, ← Matrix.mulVec_mulVec, hF_chain_zero, Matrix.mulVec_zero]
  have hG_uniq : ∀ v : ChainConfig m b → ℂ, G *ᵥ v = 0 → ∃ c : ℂ, v = c • ψ' := by
    intro v hv
    let u_prod : ProductConfig (layerOneGroupDim m b) → ℂ := fun y => (Utildeᴴ *ᵥ v) (e.symm y)
    have hFu : productParentHam φ *ᵥ u_prod = 0 := by
      funext y
      have h1 : (Utildeᴴ *ᵥ (G *ᵥ v)) (e.symm y) = 0 := by rw [hv, Matrix.mulVec_zero]; rfl
      rw [hG_eq_conj, Matrix.mulVec_mulVec] at h1
      have h2 : Utildeᴴ * (Utilde * reindexToChain hm (productParentHam φ) * Utildeᴴ) =
          reindexToChain hm (productParentHam φ) * Utildeᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUt_sm, Matrix.one_mul]
      rw [h2, ← Matrix.mulVec_mulVec] at h1
      have h3 : (reindexToChain hm (productParentHam φ) *ᵥ (Utildeᴴ *ᵥ v)) (e.symm y) =
          (productParentHam φ *ᵥ u_prod) y := by
        simp only [reindexToChain, Matrix.mulVec, dotProduct, Matrix.of_apply, u_prod]
        rw [e.apply_symm_apply]
        exact Fintype.sum_equiv e _ _ fun z => by rw [e.symm_apply_apply]
      rw [← h3]; exact h1
    rcases hF_uniq u_prod hFu with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hv_eq : Utildeᴴ *ᵥ v = c • φ_chain := by
      funext x
      have h1 := congrFun hc (e x)
      simpa [u_prod, φ_chain] using h1
    calc
      v = (Utilde * Utildeᴴ) *ᵥ v := by rw [hUt_ms, Matrix.one_mulVec]
      _ = Utilde *ᵥ (Utildeᴴ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Utilde *ᵥ (c • φ_chain) := by rw [hv_eq]
      _ = c • ψ' := Matrix.mulVec_smul Utilde c φ_chain
  -- `‖ψ'‖₂ = 1` (since `ψ'` is column `z₀ = e.symm 0` of unitary `Vmat`).
  let z₀ : ChainConfig m b := e.symm (fun j => ⟨0, hd0 j⟩)
  have hψ'_col : ψ' = fun x => Vmat x z₀ := by
    have hφ_col : φ_chain = fun x => U1 x z₀ := by
      funext x
      have hz : layerOneEquiv m b hm z₀ = fun j => ⟨0, hd0 j⟩ := (layerOneEquiv m b hm).apply_symm_apply _
      simp only [φ_chain, U1, reindexToChain, kronUnitaryMat, productStateVec, φ, Matrix.of_apply, e, hz]
    funext x
    simp only [Vmat, Matrix.mul_apply]
    change ∑ y, Utilde x y * φ_chain y = ∑ y, Utilde x y * U1 y z₀
    rw [hφ_col]
  have hψ'_norm : star ψ' ⬝ᵥ ψ' = 1 := by
    have hu := congrFun (congrFun hV_sm z₀) z₀
    simpa [hψ'_col, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using hu
  -- Every eigenvalue of `hG` belongs to `{0, 1, …, m + 1}` and `0` has multiplicity 1!
  have heig_mem : ∀ i : ChainConfig m b, hG_herm.eigenvalues i = 0 ∨ 1 ≤ hG_herm.eigenvalues i := by
    intro i
    set ev : ChainConfig m b → ℂ := ⇑(hG_herm.eigenvectorBasis i)
    set w : ChainConfig m b → ℂ := Vmatᴴ *ᵥ ev
    have hGev : G *ᵥ ev = (hG_herm.eigenvalues i : ℂ) • ev := hG_herm.mulVec_eigenvectorBasis i
    have hDw : Matrix.diagonal (fun x => (lam x : ℂ)) *ᵥ w = (hG_herm.eigenvalues i : ℂ) • w := by
      have h1 : Vmatᴴ *ᵥ (G *ᵥ ev) = (hG_herm.eigenvalues i : ℂ) • w := by
        rw [hGev, Matrix.mulVec_smul]
      conv_lhs at h1 => rw [hG_diag]
      rw [Matrix.mulVec_mulVec] at h1
      have h2 : Vmatᴴ * (Vmat * Matrix.diagonal (fun x => (lam x : ℂ)) * Vmatᴴ) =
          Matrix.diagonal (fun x => (lam x : ℂ)) * Vmatᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV_sm, Matrix.one_mul]
      rw [h2, ← Matrix.mulVec_mulVec] at h1
      exact h1
    have hw_ne : w ≠ 0 := by
      intro h0
      have hev0 : ev = 0 := by
        calc ev = (Vmat * Vmatᴴ) *ᵥ ev := by rw [hV_ms, Matrix.one_mulVec]
          _ = Vmat *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hnorm1 := hG_herm.eigenvectorBasis.orthonormal.1 i
      have : ‖hG_herm.eigenvectorBasis i‖ = 0 := by
        have : hG_herm.eigenvectorBasis i = 0 := by ext x; exact congrFun hev0 x
        rw [this, norm_zero]
      linarith
    have hex : ∃ x : ChainConfig m b, w x ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (funext hall)
    rcases hex with ⟨x₀, hx₀⟩
    have hEq := congrFun hDw x₀
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hEq
    have hlameq : (hG_herm.eigenvalues i : ℂ) = (lam x₀ : ℂ) :=
      mul_right_cancel₀ hx₀ hEq.symm
    have hlamreal : hG_herm.eigenvalues i = (configWeight hd0 (e x₀) : ℝ) :=
      Complex.ofReal_injective hlameq
    rw [hlamreal]
    rcases Nat.eq_zero_or_pos (configWeight hd0 (e x₀)) with h0 | hpos
    · left; simp [h0]
    · right; exact_mod_cast hpos
  -- Existence of a ground eigenindex `g₀` with `hG.eigenvalues g₀ = 0`!
  have hex_g0 : ∃ g₀ : ChainConfig m b, hG_herm.eigenvalues g₀ = 0 := by
    by_contra hall
    push Not at hall
    have hge1 : ∀ i, 1 ≤ hG_herm.eigenvalues i := fun i => (heig_mem i).resolve_left (hall i)
    -- Then `G` would have `⟨ψ' | G | ψ'⟩ ≥ 1`, contradicting `G *ᵥ ψ' = 0`!
    have hq0 : (star ψ' ⬝ᵥ G *ᵥ ψ').re = 0 := by rw [hGψ', dotProduct_zero, Complex.zero_re]
    have hspec := hG_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    set Ueig := hG_herm.eigenvectorUnitary
    set y : ChainConfig m b → ℂ := (star (Ueig : Matrix _ _ ℂ)) *ᵥ ψ'
    have hy_norm : ∑ i, Complex.normSq (y i) = 1 := by
      have h1 : star y ⬝ᵥ y = 1 := by
        have hsy : star y = star ψ' ᵥ* (Ueig : Matrix _ _ ℂ) := by
          funext i
          simp only [y, Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.star_apply,
            Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hsy, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Unitary.coe_star,
          Unitary.coe_mul_star_self, Matrix.one_mulVec, hψ'_norm]
      have hre := congrArg Complex.re h1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ => by simp [Complex.normSq_apply, Complex.mul_re]
    have hq_ge : 1 ≤ (star ψ' ⬝ᵥ G *ᵥ ψ').re := by
      have hquad : star ψ' ⬝ᵥ G *ᵥ ψ' =
          ∑ i, (hG_herm.eigenvalues i : ℂ) * Complex.ofReal (Complex.normSq (y i)) := by
        have hGy : G *ᵥ ψ' = (Ueig : Matrix _ _ ℂ) *ᵥ
            (Matrix.diagonal (RCLike.ofReal ∘ hG_herm.eigenvalues) *ᵥ y) := by
          calc
            G *ᵥ ψ' = ((Ueig : Matrix _ _ ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hG_herm.eigenvalues) *
                star (Ueig : Matrix _ _ ℂ)) *ᵥ ψ' := by rw [← hspec]
            _ = (Ueig : Matrix _ _ ℂ) *ᵥ
                (Matrix.diagonal (RCLike.ofReal ∘ hG_herm.eigenvalues) *ᵥ y) := by
              simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hGy]
        have hsy : star y = star ψ' ᵥ* (Ueig : Matrix _ _ ℂ) := by
          funext i
          simp only [y, Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.star_apply,
            Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        have h1 : star ψ' ⬝ᵥ (Ueig : Matrix _ _ ℂ) *ᵥ
            (Matrix.diagonal (RCLike.ofReal ∘ hG_herm.eigenvalues) *ᵥ y) =
            star y ⬝ᵥ Matrix.diagonal (RCLike.ofReal ∘ hG_herm.eigenvalues) *ᵥ y := by
          rw [hsy, Matrix.dotProduct_mulVec]
        rw [h1]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change star (y i) * ((hG_herm.eigenvalues i : ℂ) * y i) =
          (hG_herm.eigenvalues i : ℂ) * Complex.ofReal (Complex.normSq (y i))
        apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
      rw [hquad, Complex.re_sum]
      calc
        (1 : ℝ) = ∑ i, 1 * Complex.normSq (y i) := by simp [hy_norm]
        _ ≤ ∑ i, hG_herm.eigenvalues i * Complex.normSq (y i) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hge1 i) (Complex.normSq_nonneg _)
        _ = ∑ i, ((hG_herm.eigenvalues i : ℂ) * Complex.ofReal (Complex.normSq (y i))).re := by
            refine Finset.sum_congr rfl fun i _ => by simp
    linarith
  rcases hex_g0 with ⟨g₀, hg₀⟩
  -- Uniqueness of zero eigenindex: every `i ≠ g₀` has `hG_herm.eigenvalues i ≥ 1`!
  have hgap : ∀ i : ChainConfig m b, i ≠ g₀ → 1 ≤ hG_herm.eigenvalues i := by
    intro i hi
    rcases heig_mem i with h0 | h1
    · exfalso
      have hv0 : G *ᵥ ⇑(hG_herm.eigenvectorBasis g₀) = 0 := by
        rw [hG_herm.mulVec_eigenvectorBasis g₀, hg₀]; simp
      have hvi : G *ᵥ ⇑(hG_herm.eigenvectorBasis i) = 0 := by
        rw [hG_herm.mulVec_eigenvectorBasis i, h0]; simp
      rcases hG_uniq _ hv0 with ⟨c₀, hc₀⟩
      rcases hG_uniq _ hvi with ⟨c₁, hc₁⟩
      have horth := orthonormal_iff_ite.mp hG_herm.eigenvectorBasis.orthonormal g₀ i
      simp only [Ne.symm hi, ↓reduceIte] at horth
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      have hdot : star (⇑(hG_herm.eigenvectorBasis g₀)) ⬝ᵥ ⇑(hG_herm.eigenvectorBasis i) = 0 := by
        rw [dotProduct_comm]; exact horth
      rw [hc₀, hc₁, star_smul, smul_dotProduct, dotProduct_smul, hψ'_norm, smul_eq_mul, smul_eq_mul,
        mul_one] at hdot
      rcases mul_eq_zero.mp hdot with hc0 | hc1
      · have hc0' : c₀ = 0 := star_eq_zero.mp hc0
        have hn1 := hG_herm.eigenvectorBasis.orthonormal.1 g₀
        have heq0 : hG_herm.eigenvectorBasis g₀ = 0 := by ext x; simpa [hc0'] using congrFun hc₀ x
        rw [heq0, norm_zero] at hn1; linarith
      · have hn1 := hG_herm.eigenvectorBasis.orthonormal.1 i
        have heq0 : hG_herm.eigenvectorBasis i = 0 := by ext x; simpa [hc1] using congrFun hc₁ x
        rw [heq0, norm_zero] at hn1; linarith
    · exact h1
  -- Ground projector equals `|ψ'⟩⟨ψ'|`!
  have hgp : groundProjector hG_herm g₀ = ketBra ψ' ψ' := by
    have hv0 : G *ᵥ ⇑(hG_herm.eigenvectorBasis g₀) = 0 := by
      rw [hG_herm.mulVec_eigenvectorBasis g₀, hg₀]; simp
    rcases hG_uniq _ hv0 with ⟨c₀, hc₀⟩
    have hc0_nsq : Complex.normSq c₀ = 1 := by
      have h1 := orthonormal_iff_ite.mp hG_herm.eigenvectorBasis.orthonormal g₀ g₀
      simp only [↓reduceIte] at h1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hc₀, star_smul, smul_dotProduct,
        dotProduct_smul, hψ'_norm, smul_eq_mul, smul_eq_mul, mul_one] at h1
      have hre := congrArg Complex.re h1
      simpa [Complex.normSq_apply, Complex.mul_re] using hre
    have hc0_mul : c₀ * star c₀ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, hc0_nsq, Complex.ofReal_one]
    ext x y
    unfold groundProjector ketBra
    rw [Unitary.conjStarAlgAut_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcol : ∀ z : ChainConfig m b,
        (hG_herm.eigenvectorUnitary : Matrix _ _ ℂ) z g₀ = c₀ * ψ' z := fun z => by
      have h1 := congrFun hc₀ z
      simpa [Matrix.IsHermitian.eigenvectorUnitary_apply] using h1
    rw [hcol x, hcol y, star_mul']
    calc
      c₀ * ψ' x * (star c₀ * star (ψ' y)) = (c₀ * star c₀) * (ψ' x * star (ψ' y)) := by ring
      _ = ψ' x * star (ψ' y) := by rw [hc0_mul, one_mul]
  -- Operator norm bound `‖G‖ ≤ N / Ω + 1 = m + 1`.
  have hN_div : (N : ℝ) / (Ω : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by
    have hΩpos : (0 : ℝ) < (Ω : ℝ) := by dsimp [Ω]; positivity
    have hΩne : (Ω : ℝ) ≠ 0 := ne_of_gt hΩpos
    dsimp only [N]
    push_cast
    field_simp [hΩne]
  have hnorm : ‖G‖ ≤ (N : ℝ) / (Ω : ℝ) + 1 := by
    rw [hN_div]
    refine opNorm_le_of_unitary_diag Vgrp lam ((m + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) hG_diag fun x => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [lam]
    exact_mod_cast (show configWeight hd0 (e x) ≤ m + 1 by
      calc configWeight hd0 (e x) ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_filter_le _ _
        _ = m + 1 := Fintype.card_fin (m + 1))
  -- Exact spectrum `{0, 1, …, m + 1}` inherited from `F` via unitary conjugation `Utilde ∘ e`.
  have hG_eigs : ∀ k : ℕ, k ≤ m + 1 → ∃ v : ChainConfig m b → ℂ, v ≠ 0 ∧ G *ᵥ v = (k : ℂ) • v := by
    intro k hk
    rcases hF_eigs k hk with ⟨w, hw_ne, hFw⟩
    let w_chain : ChainConfig m b → ℂ := fun x => w (e x)
    let v : ChainConfig m b → ℂ := Utilde *ᵥ w_chain
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      have hw0 : w_chain = 0 := by
        calc w_chain = (Utildeᴴ * Utilde) *ᵥ w_chain := by rw [hUt_sm, Matrix.one_mulVec]
          _ = Utildeᴴ *ᵥ v := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      exact hw_ne (funext fun y => by
        have := congrFun hw0 (e.symm y); simpa [w_chain] using this)
    · rw [hG_eq_conj]
      dsimp only [v]
      rw [Matrix.mulVec_mulVec]
      have h1 : Utilde * reindexToChain hm (productParentHam φ) * Utildeᴴ * Utilde =
          Utilde * reindexToChain hm (productParentHam φ) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hUt_sm, Matrix.mul_one]
      rw [h1, ← Matrix.mulVec_mulVec]
      have h2 : reindexToChain hm (productParentHam φ) *ᵥ w_chain = (k : ℂ) • w_chain := by
        funext x
        have h3 : (reindexToChain hm (productParentHam φ) *ᵥ w_chain) x = (productParentHam φ *ᵥ w) (e x) := by
          simp only [reindexToChain, Matrix.mulVec, dotProduct, Matrix.of_apply, w_chain]
          exact Fintype.sum_equiv e _ _ fun _ => rfl
        rw [h3, hFw]; rfl
      rw [h2, Matrix.mulVec_smul]
  -- Exact `2 Ω` locality of every summand `g j = Utilde * reindexToChain hm (singleBlockProjector φ j) * Utildeᴴ`!
  have hloc : ∀ j : Fin (m + 1),
      ActsOnBlockSet (localTermBlockSupport j) (g j) ∧
      (localTermBlockSupport j).card * b ≤ 2 * Ω := by
    intro j
    refine ⟨?_, ?_⟩
    · -- Express `localTermBlockSupport j` as the union of Layer-2 pairs `P j ⊆ Fin m`.
      let P : Finset (Fin m) :=
        Finset.univ.filter fun p : Fin m =>
          if j.val = 0 then p.val = 0
          else if j.val = m then p.val = m - 1
          else p.val = j.val - 1 ∨ p.val = j.val
      have hS_eq : localTermBlockSupport j =
          Finset.univ.filter fun q : Fin (2 * m) => (⟨q.val / 2, by omega⟩ : Fin m) ∈ P := by
        ext q
        have hq_lt := q.isLt
        simp only [localTermBlockSupport, P, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h0 : j.val = 0
        · simp only [h0, ↓reduceIte]; omega
        · by_cases hlast : j.val = m
          · have hm0 : m ≠ 0 := by omega
            simp [hlast, hm0]; omega
          · simp only [h0, hlast, ↓reduceIte]; omega
      rw [hS_eq]
      apply actsOnBlockSet_conj_layerTwo U2 P
      -- Show `reindexToChain hm (singleBlockProjector φ j)` acts strictly on `S(P)`.
      set S := Finset.univ.filter fun q : Fin (2 * m) => (⟨q.val / 2, by omega⟩ : Fin m) ∈ P
      -- Coordinates of `e x i` for `i ≠ j` depend only on blocks outside group `j`,
      -- while group `j`'s blocks are contained in `S`!
      have hgroup_in_S : ∀ (x y : ChainConfig m b),
          (∀ q ∈ S, x q = y q) → e x j = e y j := by
        intro x y hin
        dsimp only [e, layerOneEquiv, Equiv.coe_fn_mk]
        by_cases h0 : j.val = 0
        · simp only [h0, ↓reduceDIte]
          have hq0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ S := by
            rw [← hS_eq]; simp [localTermBlockSupport, h0]
          rw [hin _ hq0]
        · by_cases hlast : j.val = m
          · have hm0 : m ≠ 0 := by omega
            simp only [hlast, hm0, ↓reduceDIte]
            have hqm : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈ S := by
              rw [← hS_eq]; simp [localTermBlockSupport, hlast, hm0]; omega
            rw [hin _ hqm]
          · simp only [h0, hlast, ↓reduceDIte]
            have hq1 : (⟨2 * j.val - 1, by omega⟩ : Fin (2 * m)) ∈ S := by
              rw [← hS_eq]; simp only [localTermBlockSupport, h0, hlast, Finset.mem_filter,
                Finset.mem_univ, true_and, ↓reduceIte]; omega
            have hq2 : (⟨2 * j.val, by omega⟩ : Fin (2 * m)) ∈ S := by
              rw [← hS_eq]; simp only [localTermBlockSupport, h0, hlast, Finset.mem_filter,
                Finset.mem_univ, true_and, ↓reduceIte]; omega
            rw [hin _ hq1, hin _ hq2]
      have hoff_iff : ∀ (x y : ChainConfig m b),
          (∀ i : Fin (m + 1), i ≠ j → e x i = e y i) → (∀ q ∉ S, x q = y q) := by
        intro x y hneq q hq
        have hq_lt := q.isLt
        have hq_not_group : ∀ (h0 : q.val = 0), j.val ≠ 0 := by
          intro hq0 hj0; apply hq; rw [← hS_eq]; simp [localTermBlockSupport, hj0, hq0]
        by_cases hq0 : q.val = 0
        · have hj0 : (⟨0, by omega⟩ : Fin (m + 1)) ≠ j :=
            fun h => hq_not_group hq0 (congrArg Fin.val h).symm
          have h1 := hneq ⟨0, by omega⟩ hj0
          dsimp only [e, layerOneEquiv, Equiv.coe_fn_mk] at h1
          simp only [↓reduceDIte, cast_inj] at h1
          have hqeq : q = ⟨0, by omega⟩ := Fin.ext hq0
          rwa [hqeq]
        · by_cases hql : q.val = 2 * m - 1
          · have hjm : (⟨m, by omega⟩ : Fin (m + 1)) ≠ j := by
              intro h; apply hq; rw [← hS_eq]
              have hjm' : j.val = m := (congrArg Fin.val h).symm
              have hm0 : m ≠ 0 := by omega
              simp [localTermBlockSupport, hjm', hm0]; omega
            have h1 := hneq ⟨m, by omega⟩ hjm
            dsimp only [e, layerOneEquiv, Equiv.coe_fn_mk] at h1
            have hm0 : m ≠ 0 := by omega
            simp only [hm0, ↓reduceDIte, cast_inj] at h1
            have hqeq : q = ⟨2 * m - 1, by omega⟩ := Fin.ext hql
            rwa [hqeq]
          · by_cases hodd : q.val % 2 = 1
            · have hi_lt : (q.val + 1) / 2 < m + 1 := by omega
              have hij : (⟨(q.val + 1) / 2, hi_lt⟩ : Fin (m + 1)) ≠ j := by
                intro h; apply hq; rw [← hS_eq]
                have hv : j.val = (q.val + 1) / 2 := (congrArg Fin.val h).symm
                have hj0 : j.val ≠ 0 := by omega
                have hjm : j.val ≠ m := by omega
                simp only [localTermBlockSupport, hj0, hjm, Finset.mem_filter, Finset.mem_univ,
                  true_and, ↓reduceIte]; omega
              have h1 := hneq ⟨(q.val + 1) / 2, hi_lt⟩ hij
              dsimp only [e, layerOneEquiv, Equiv.coe_fn_mk] at h1
              have hne0 : (q.val + 1) / 2 ≠ 0 := by omega
              have hnem : (q.val + 1) / 2 ≠ m := by omega
              simp only [hne0, hnem, ↓reduceDIte, cast_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at h1
              have hqeq : q = ⟨2 * ((q.val + 1) / 2) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hqeq]; exact h1.1
            · have hi_lt : q.val / 2 < m + 1 := by omega
              have hij : (⟨q.val / 2, hi_lt⟩ : Fin (m + 1)) ≠ j := by
                intro h; apply hq; rw [← hS_eq]
                have hv : j.val = q.val / 2 := (congrArg Fin.val h).symm
                have hj0 : j.val ≠ 0 := by omega
                have hjm : j.val ≠ m := by omega
                simp only [localTermBlockSupport, hj0, hjm, Finset.mem_filter, Finset.mem_univ,
                  true_and, ↓reduceIte]; omega
              have h1 := hneq ⟨q.val / 2, hi_lt⟩ hij
              dsimp only [e, layerOneEquiv, Equiv.coe_fn_mk] at h1
              have hne0 : q.val / 2 ≠ 0 := by omega
              have hnem : q.val / 2 ≠ m := by omega
              simp only [hne0, hnem, ↓reduceDIte, cast_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at h1
              have hqeq : q = ⟨2 * (q.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hqeq]; exact h1.2
      refine ⟨?_, ?_⟩
      · intro x y ⟨q, hq, hxy⟩
        simp only [reindexToChain, singleBlockProjector, Matrix.of_apply]
        have hnot : ¬ ∀ i : Fin (m + 1), i ≠ j → layerOneEquiv m b hm x i = layerOneEquiv m b hm y i :=
          fun h => hxy (hoff_iff x y h q hq)
        simp only [hnot, ite_false, zero_mul]
      · intro x y x' y' hin hout hout'
        simp only [reindexToChain, singleBlockProjector, Matrix.of_apply]
        have hejx : layerOneEquiv m b hm x' j = layerOneEquiv m b hm x j :=
          hgroup_in_S x' x fun q hq => (hin q hq).1
        have hejy : layerOneEquiv m b hm y' j = layerOneEquiv m b hm y j :=
          hgroup_in_S y' y fun q hq => (hin q hq).2
        have hcond_iff : (∀ i : Fin (m + 1), i ≠ j → layerOneEquiv m b hm x' i = layerOneEquiv m b hm y' i) ↔
            (∀ i : Fin (m + 1), i ≠ j → layerOneEquiv m b hm x i = layerOneEquiv m b hm y i) := by
          -- Check each group `i ≠ j` directly on its 1 or 2 constituent blocks!
          have hgrp_eq : ∀ (i : Fin (m + 1)), i ≠ j →
              (layerOneEquiv m b hm x' i = layerOneEquiv m b hm y' i ↔
               layerOneEquiv m b hm x i = layerOneEquiv m b hm y i) := by
            intro i hij
            have hblk : ∀ q : Fin (2 * m), x' q = y' q ↔ x q = y q := by
              intro q
              by_cases hq : q ∈ S
              · rw [(hin q hq).1, (hin q hq).2]
              · simp [hout q hq, hout' q hq]
            dsimp only [layerOneEquiv, Equiv.coe_fn_mk]
            by_cases hi0 : i.val = 0
            · simp only [hi0, ↓reduceDIte, cast_inj]; exact hblk ⟨0, by omega⟩
            · by_cases hil : i.val = m
              · have hm0 : m ≠ 0 := by omega
                simp only [hil, hm0, ↓reduceDIte, cast_inj]; exact hblk ⟨2 * m - 1, by omega⟩
              · simp only [hi0, hil, ↓reduceDIte, cast_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
                exact and_congr (hblk ⟨2 * i.val - 1, by omega⟩) (hblk ⟨2 * i.val, by omega⟩)
          exact forall_congr' fun i => imp_congr_right fun hij => hgrp_eq i hij
        rw [hejx, hejy]
        congr 1
        split_ifs with h1 h2 h2
        · rfl
        · exact (h2 (hcond_iff.mp h1)).elim
        · exact (h1 (hcond_iff.mpr h2)).elim
        · rfl
    · have hc := localTermBlockSupport_card_le_four j
      dsimp only [Ω]
      nlinarith
  exact ⟨hG_herm, g₀, hg₀, hgap, hgp, hGψ', hG_uniq, hnorm, hG_eigs, hloc⟩

/-! ## Section VIII.D: Lemma 8, Full Theorem 9 Certificate, and Resource Scaling (Eqs. (110)–(117)) -/

/-- Trace norm of any rank-one outer product `|u⟩⟨v|` equals `‖u‖₂ * ‖v‖₂`. -/
private theorem traceNorm_ketBra {I : Type*} [Fintype I] [DecidableEq I]
    (u v : I → ℂ) :
    (ketBra u v).traceNorm = Real.sqrt (∑ i : I, Complex.normSq (u i)) *
      Real.sqrt (∑ i : I, Complex.normSq (v i)) := by
  set A := ketBra u v
  set nu := Real.sqrt (∑ i : I, Complex.normSq (u i))
  set nv := Real.sqrt (∑ i : I, Complex.normSq (v i))
  have hnu_nn : 0 ≤ nu := Real.sqrt_nonneg _
  have hnv_nn : 0 ≤ nv := Real.sqrt_nonneg _
  have hAHA : Aᴴ * A = Complex.ofReal (nu ^ 2) • ketBra v v := by
    have hsq : nu ^ 2 = ∑ i : I, Complex.normSq (u i) :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    ext i j
    simp only [A, ketBra, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
    have hsum : (∑ k : I, star (u k) * v i * (u k * star (v j))) =
        (∑ k : I, Complex.ofReal (Complex.normSq (u k))) * (v i * star (v j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hns : star (u k) * u k = Complex.ofReal (Complex.normSq (u k)) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      calc
        star (u k) * v i * (u k * star (v j)) = (star (u k) * u k) * (v i * star (v j)) := by ring
        _ = Complex.ofReal (Complex.normSq (u k)) * (v i * star (v j)) := by rw [hns]
    rw [hsum, ← Complex.ofReal_sum, ← hsq]
  -- `A.traceNorm = (√(Aᴴ A)).trace.re` via `Matrix.traceNorm_eq_trace_posPart` / `singularValues`!
  -- Specifically, `|A| = √(Aᴴ A) = (nu / nv) • |v⟩⟨v|` (when `nv > 0`, and `0` when `nv = 0`).
  by_cases hnv0 : nv = 0
  · have hv0 : v = 0 := by
      have hsq : ∑ i : I, Complex.normSq (v i) = 0 := by
        have := congrArg (· ^ 2) hnv0
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _), zero_pow (by norm_num)] at this
      funext i
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hsq i (Finset.mem_univ i))
    have hA0 : A = 0 := by ext i j; simp [A, ketBra, hv0]
    rw [hA0, Matrix.traceNorm_zero, hnv0, mul_zero]
  · have hnv_pos : 0 < nv := lt_of_le_of_ne hnv_nn (Ne.symm hnv0)
    set M : Matrix I I ℂ := Complex.ofReal (nu / nv) • ketBra v v
    have hM_psd : M.PosSemidef := by
      have hkb : (ketBra v v).PosSemidef := by
        let C : Matrix I (Fin 1) ℂ := Matrix.of fun i _ => v i
        have hC : ketBra v v = C * Cᴴ := by
          ext i j; simp [ketBra, C, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hC]; exact Matrix.posSemidef_self_mul_conjTranspose C
      rw [show M = (nu / nv : ℝ) • ketBra v v by ext i j; simp [M, Complex.real_smul]]
      exact hkb.smul (div_nonneg hnu_nn (le_of_lt hnv_pos))
    have hM_sq : M * M = Aᴴ * A := by
      rw [hAHA]
      have hv_dot : ∑ k : I, star (v k) * v k = Complex.ofReal (nv ^ 2) := by
        have hsq : nv ^ 2 = ∑ k : I, Complex.normSq (v k) :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        rw [hsq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
      ext i j
      simp only [M, ketBra, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hpull : (∑ k : I, (Complex.ofReal (nu / nv) * (v i * star (v k))) *
          (Complex.ofReal (nu / nv) * (v k * star (v j)))) =
          Complex.ofReal (nu / nv) * Complex.ofReal (nu / nv) *
            (∑ k : I, star (v k) * v k) * (v i * star (v j)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull, hv_dot, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1; congr 1
      field_simp [hnv0]
    open MatrixOrder in
    have hsqrt_eq : CFC.sqrt (Aᴴ * A) = M :=
      (CFC.sqrt_eq_iff (Aᴴ * A) M
        (Matrix.posSemidef_conjTranspose_mul_self A).nonneg hM_psd.nonneg).mpr hM_sq
    rw [Matrix.traceNorm, hsqrt_eq]
    have hM_tr : M.trace = Complex.ofReal (nu * nv) := by
      have hv_sum : ∑ i : I, Complex.ofReal (Complex.normSq (v i)) = Complex.ofReal (nv ^ 2) := by
        rw [← Complex.ofReal_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
      simp only [M, ketBra, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have h1 : (∑ i : I, Complex.ofReal (nu / nv) * (v i * star (v i))) =
          Complex.ofReal (nu / nv) * ∑ i : I, Complex.ofReal (Complex.normSq (v i)) := by
        rw [← Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj]
      rw [h1, hv_sum, ← Complex.ofReal_mul]
      congr 1; field_simp [hnv0]
    rw [hM_tr]; simp

/-- **Lemma 8 (Supplement VIII.D, p. 29, Eq. (110))**:
For any two normalized pure state vectors `ψ, ψ' : I → ℂ` (`∑ |ψ_i|² = 1`, `∑ |ψ'_i|² = 1`),
if `‖|ψ⟩ - |ψ'⟩‖₂ ≤ ε` then `‖|ψ⟩⟨ψ| - |ψ'⟩⟨ψ'|‖₁ ≤ 2 ε`. -/
public theorem lemma8_pure_state_traceNorm_le {I : Type*} [Fintype I] [DecidableEq I]
    (ψ ψ' : I → ℂ)
    (hψ : ∑ i : I, Complex.normSq (ψ i) = 1)
    (hψ' : ∑ i : I, Complex.normSq (ψ' i) = 1)
    {ε : ℝ} (hdist : Real.sqrt (∑ i : I, Complex.normSq (ψ i - ψ' i)) ≤ ε) :
    (ketBra ψ ψ - ketBra ψ' ψ').traceNorm ≤ 2 * ε := by
  have hdecomp : ketBra ψ ψ - ketBra ψ' ψ' = ketBra ψ (ψ - ψ') + ketBra (ψ - ψ') ψ' := by
    ext i j
    simp only [ketBra, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Pi.sub_apply, star_sub]
    ring
  rw [hdecomp]
  calc
    (ketBra ψ (ψ - ψ') + ketBra (ψ - ψ') ψ').traceNorm
      ≤ (ketBra ψ (ψ - ψ')).traceNorm + (ketBra (ψ - ψ') ψ').traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ = Real.sqrt (∑ i : I, Complex.normSq (ψ i)) * Real.sqrt (∑ i : I, Complex.normSq (ψ i - ψ' i)) +
        Real.sqrt (∑ i : I, Complex.normSq (ψ i - ψ' i)) * Real.sqrt (∑ i : I, Complex.normSq (ψ' i)) := by
        rw [traceNorm_ketBra, traceNorm_ketBra]; rfl
    _ = 2 * Real.sqrt (∑ i : I, Complex.normSq (ψ i - ψ' i)) := by
        rw [hψ, hψ', Real.sqrt_one, one_mul, mul_one]; ring
    _ ≤ 2 * ε := by linarith

/-- **Theorem 9 (Supplement VIII.D, p. 29, Eqs. (111)–(116), closing `c003`)**:
For the concrete two-layer approximate quench state `|ψ'⟩ = Ũ |φ⟩` and its concrete `2 Ω`-local
parent Hamiltonian `G = ∑_{j=0}^m g_j` constructed in `theorem6_local_quench_parent_hamiltonian`:
given ANY normalized time-evolved state `|ψ(t)⟩` with `ε`-QCA vector approximation
`‖|ψ(t)⟩ - |ψ'⟩‖₂ ≤ ε := (1/2) (I / (2 N) - γ)` (supplied by Theorem 5 when
`Ω ≥ c₀ |t| + c₁ log(2 N / (I / (2 N) - γ))` and `I > 2 N γ`), and ANY laboratory density matrix `ρ`
at trace distance `γ = ‖ρ - |ψ(t)⟩⟨ψ(t)|‖₁`, the measured local parent energy certifies
`1 - I ≤ 1 - Tr(G ρ) ≤ ⟨ψ' | ρ | ψ'⟩`. -/
public theorem theorem9_local_quench_certification
    {m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (W : (j : Fin (m + 1)) → Matrix.unitaryGroup (Fin (layerOneGroupDim m b j)) ℂ)
    (U2 : Fin m → PairUnitary b)
    (ψt : ChainConfig m b → ℂ) (hψt_norm : ∑ x, Complex.normSq (ψt x) = 1)
    (ρ : Matrix (ChainConfig m b) (ChainConfig m b) ℂ) (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    {Imax γ : ℝ} (hγ : (ρ - ketBra ψt ψt).traceNorm ≤ γ)
    (_hI_gt : 2 * ((m * (2 * b) : ℕ) : ℝ) * γ < Imax)
    (hQCA :
      let hd0 : ∀ j : Fin (m + 1), 0 < layerOneGroupDim m b j := fun j => by
        unfold layerOneGroupDim; split_ifs <;> positivity
      let φ : (j : Fin (m + 1)) → Fin (layerOneGroupDim m b j) → ℂ :=
        fun j k => (W j).1 k ⟨0, hd0 j⟩
      let ψ' : ChainConfig m b → ℂ :=
        layerTwoUnitaryMat U2 *ᵥ (fun x => productStateVec φ (layerOneEquiv m b hm x))
      Real.sqrt (∑ x, Complex.normSq (ψt x - ψ' x)) ≤
        (1 / 2 : ℝ) * (Imax / (2 * ((m * (2 * b) : ℕ) : ℝ)) - γ)) :
    let hd0 : ∀ j : Fin (m + 1), 0 < layerOneGroupDim m b j := fun j => by
      unfold layerOneGroupDim; split_ifs <;> positivity
    let φ : (j : Fin (m + 1)) → Fin (layerOneGroupDim m b j) → ℂ :=
      fun j k => (W j).1 k ⟨0, hd0 j⟩
    let Utilde := layerTwoUnitaryMat U2
    let ψ' : ChainConfig m b → ℂ := Utilde *ᵥ (fun x => productStateVec φ (layerOneEquiv m b hm x))
    let G : Matrix (ChainConfig m b) (ChainConfig m b) ℂ :=
      ∑ j : Fin (m + 1), Utilde * reindexToChain hm (singleBlockProjector φ j) * Utildeᴴ
    1 - Imax ≤ 1 - (G * ρ).trace.re ∧
    1 - (G * ρ).trace.re ≤ (Matrix.trace (ketBra ψ' ψ' * ρ)).re := by
  intro hd0 φ Utilde ψ' G
  set Ω : ℕ := 2 * b
  set N : ℕ := m * Ω
  rcases theorem6_local_quench_parent_hamiltonian hm hb W U2 with
    ⟨hG, g₀, hg₀, hgap, hgp, _, _, hnorm, _, _⟩
  -- Check `‖ψ'‖₂ = 1` from `ketBra ψ' ψ' = groundProjector hG g₀` (trace 1).
  have hψ'_norm : ∑ x, Complex.normSq (ψ' x) = 1 := by
    have htr : (ketBra ψ' ψ').trace = 1 := by
      rw [← hgp]
      unfold groundProjector
      rw [Unitary.conjStarAlgAut_apply]
      have h1 : ((hG.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun i : ChainConfig m b => if i = g₀ then (1 : ℂ) else 0) *
          star (hG.eigenvectorUnitary : Matrix _ _ ℂ)).trace =
          (Matrix.diagonal (fun i : ChainConfig m b => if i = g₀ then (1 : ℂ) else 0)).trace := by
        rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
      rw [h1]
      simp [Matrix.trace, Matrix.diag]
    have hre := congrArg Complex.re htr
    simp only [ketBra, Matrix.trace, Matrix.diag, Matrix.of_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun x _ => by simp [Complex.normSq_apply, Complex.mul_re]
  set ε : ℝ := (1 / 2 : ℝ) * (Imax / (2 * (N : ℝ)) - γ)
  have htrace_approx : (ketBra ψt ψt - groundProjector hG g₀).traceNorm ≤
      Imax / (2 * (N : ℝ)) - (ρ - ketBra ψt ψt).traceNorm := by
    rw [hgp]
    have hL8 : (ketBra ψt ψt - ketBra ψ' ψ').traceNorm ≤ 2 * ε :=
      lemma8_pure_state_traceNorm_le ψt ψ' hψt_norm hψ'_norm hQCA
    have h2ε : 2 * ε = Imax / (2 * (N : ℝ)) - γ := by dsimp [ε]; ring
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by dsimp [N, Ω]; nlinarith
    exact_mod_cast this
  have hΩ1 : (1 : ℝ) ≤ (Ω : ℝ) := by
    have : 1 ≤ Ω := by dsimp [Ω]; omega
    exact_mod_cast this
  have hres := infidelity_le_of_quench_approximation G ρ (ketBra ψt ψt) hG hρ hρ_tr g₀ hg₀ hgap
    hN1 hΩ1 hnorm htrace_approx
  rw [hgp] at hres
  exact hres

/-- **Theorem 9 Resource Scaling (Supplement VIII.D, Eq. (117), `resource`)**:
At `γ = 0` (`ρ = |ψ(t)⟩⟨ψ(t)|`), Eq. (111)'s width condition specializes to Eq. (117):
`c₀ |t| + c₁ log(2 N / (I / (2 N))) = c₀ |t| + 2 c₁ log N + c₁ log(1 / I) + c₁ log 4`,
and the local reduced-density-matrix tomography cost `N * 4^{2 Ω}` scales polynomially in `N`
and `1 / I` and exponentially in `|t|`:
`N * 4 ^ (2 * (c₀ |t| + c₁ log(4 N² / I))) =
  4 ^ (2 * c₁ * log 4) * exp((2 * c₀ * log 4) * |t|) * N ^ (1 + 4 * c₁ * log 4) * (1 / I) ^ (2 * c₁ * log 4)`. -/
public theorem theorem9_resource_scaling_eq117
    {N Imax t c₀ c₁ : ℝ} (hN : 0 < N) (hI : 0 < Imax) :
    let Ω₀ := c₀ * |t| + c₁ * Real.log (2 * N / (Imax / (2 * N)))
    Ω₀ = c₀ * |t| + (2 * c₁) * Real.log N + c₁ * Real.log (1 / Imax) + c₁ * Real.log 4 ∧
    N * (4 : ℝ) ^ (2 * Ω₀) =
      (4 : ℝ) ^ (2 * c₁ * Real.log 4) *
      Real.exp ((2 * c₀ * Real.log 4) * |t|) *
      N ^ (1 + 4 * c₁ * Real.log 4) *
      (1 / Imax) ^ (2 * c₁ * Real.log 4) := by
  intro Ω₀
  have harg : 2 * N / (Imax / (2 * N)) = 4 * N ^ 2 * (1 / Imax) := by
    have hIne : Imax ≠ 0 := ne_of_gt hI
    have hNne : N ≠ 0 := ne_of_gt hN
    field_simp [hIne, hNne]; ring
  have hlog : Real.log (2 * N / (Imax / (2 * N))) =
      Real.log 4 + 2 * Real.log N + Real.log (1 / Imax) := by
    rw [harg, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hΩ_eq : Ω₀ = c₀ * |t| + (2 * c₁) * Real.log N + c₁ * Real.log (1 / Imax) + c₁ * Real.log 4 := by
    dsimp only [Ω₀]; rw [hlog]; ring
  refine ⟨hΩ_eq, ?_⟩
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have h1Ipos : (0 : ℝ) < 1 / Imax := div_pos zero_lt_one hI
  rw [hΩ_eq, Real.rpow_def_of_pos h4pos, Real.rpow_def_of_pos h4pos,
    Real.rpow_def_of_pos hN, Real.rpow_def_of_pos h1Ipos]
  conv_lhs =>
    rw [show N = Real.exp (Real.log N) from (Real.exp_log hN).symm]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.log_exp]
  congr 1; ring

/-! ## Separated Source Errata (`e001`, `e002`, `e003`, `e004`) -/

/-- **Erratum `e001` (PDF p. 32 / Supplement p. 26, Lemma 4 Eqs. (93) & (95))**:
1. Eq. (93) prints `H = ∑_{i=1}^{N - k + 1} h_i` with `k` undefined (copied from Eq. (83)): for any
   `k ≠ 1`, `N - k + 1 ≠ N` (with `k ≤ N + 1`).
2. Eq. (95) defines the product eigenbasis index set as `{1, 2, …, N}^{⊗ N}` (cardinality `N ^ N`)
   instead of `∏_{i=1}^N {1, …, d_i}` (cardinality `2 ^ N` for `N` qubits): `N ^ N ≠ 2 ^ N` for
   every `N ≠ 2` (`N ≥ 1`), and indices `ℓ_i > 2` are out of bounds for qubits when `N ≥ 3`. -/
public theorem erratum_e001_supp_p26_lemma4_sum_and_index_set (N k : ℕ)
    (hk_ne : k ≠ 1) (hk_le : k ≤ N) (hN_ge3 : 3 ≤ N) :
    (N - k + 1 ≠ N) ∧ (N ^ N ≠ 2 ^ N) ∧ (2 < N) := by
  refine ⟨by omega, ?_, by omega⟩
  have hlt : 2 ^ N < N ^ N := Nat.pow_lt_pow_left (by omega) (by omega)
  omega

/-- **Erratum `e002` (PDF p. 33 / Supplement p. 27, Theorem 5 Eq. (97))**:
Eq. (97) prints the Layer-1 block unitary as
`V_1 ⊗ V_{23} ⊗ V_{34} ⊗ … ⊗ V_{\mathcal{N}-2,\mathcal{N}-1} ⊗ V_{\mathcal{N}-1}`:
1. `V_{23}` and `V_{34}` overlap on block `3` (`3 ∈ {2, 3} ∩ {3, 4}`), violating disjointness of
   tensor-product factors (the correct odd-even pairing is `V_1 ⊗ V_{23} ⊗ V_{45} ⊗ … ⊗ V_{\mathcal{N}}`).
2. For every `\mathcal{N} ≥ 2`, the final factor `V_{\mathcal{N}-1}` overlaps block `\mathcal{N} - 1`
   of `V_{\mathcal{N}-2,\mathcal{N}-1}` and omits block `\mathcal{N}` (`\mathcal{N} - 1 ≠ \mathcal{N}`). -/
public theorem erratum_e002_supp_p27_thm5_eq97_overlapping_blocks (Nblk : ℕ) (hN : 2 ≤ Nblk) :
    ((3 : ℕ) ∈ ({2, 3} : Finset ℕ) ∧ (3 : ℕ) ∈ ({3, 4} : Finset ℕ)) ∧
    ((Nblk - 1) ∈ ({Nblk - 2, Nblk - 1} : Finset ℕ) ∧ Nblk ≠ Nblk - 1) := by
  refine ⟨by decide, ⟨by simp, by omega⟩⟩

/-- **Erratum `e003` (PDF p. 34 / Supp. p. 28 Theorem 6 & PDF p. 35 / Supp. p. 29 Lemma 8 proof)**:
1. Theorem 6 asserts `G = ∑_{j=1}^{N/Ω + 1} g_j` has "largest eigenvalue `N / Ω + 1`" without
   requiring `Ω ∣ N`: whenever `¬ Ω ∣ N` (`Ω ≥ 1`), `(N : ℝ) / Ω + 1` is NOT an integer (e.g.
   `N = 3, Ω = 2` gives `5/2 ∉ ℤ`), whereas every eigenvalue of a sum of commuting orthogonal
   projectors is a natural number.
2. In the proof of Lemma 8 (Supp. p. 29), the paper writes the equality `1 - F = ε² - ε⁴ / 4`
   instead of the inequality `1 - F ≤ ε² - ε⁴ / 4` (for `0 ≤ ε ≤ √2`): for identical pure states
   `|ψ⟩ = |ψ'⟩` (`F = 1`) and `ε = 1`, `1 - F = 0 ≠ 3 / 4 = ε² - ε⁴ / 4`. -/
public theorem erratum_e003_supp_p28_29_thm6_divisibility_and_lemma8_equality :
    (∀ (k : ℤ), ((3 : ℝ) / 2 + 1) ≠ (k : ℝ)) ∧
    ((1 : ℝ) - 1 ≠ (1 : ℝ) ^ 2 - (1 : ℝ) ^ 4 / 4) := by
  refine ⟨?_, by norm_num⟩
  intro k hk
  have h1 : (5 : ℝ) = 2 * (k : ℝ) := by linarith
  have h2 : (5 : ℤ) = 2 * k := by exact_mod_cast h1
  omega

/-- **Erratum `e004` (PDF pp. 28–29 / Supplement pp. 22–23, DFE variance Eqs. (65)–(66), (72)–(74))**:
In the derivation of unbiasedness of the direct-fidelity-estimation variance estimator, Eqs. (65)–(66)
and (72)–(74) print the inner double sum as `∑_{n,n'=1}^{N_m}` (instead of `n = 1..N_m, n' = 1..N_{m'}`)
while dividing by `N_m N_{m'}`. Summing `N_m` equal expectation terms `F` divided by `N_{m'}` gives
`(N_m / N_{m'}) * F² ≠ F²` whenever `N_m ≠ N_{m'}` and `F ≠ 0` (contradicting Eq. (75) under the
variable-shot schedule `N_k ∝ (σ^k)^{-2}` used in the paper's experiment on Supp. p. 20). -/
public theorem erratum_e004_supp_p22_23_dfe_variance_shot_index
    (Nm Nm' : ℕ) (hNm : 0 < Nm) (hNm' : 0 < Nm') (hne : Nm ≠ Nm') {F : ℝ} (hF : F ≠ 0) :
    (1 / ((Nm : ℝ) * (Nm' : ℝ))) * (∑ _n ∈ Finset.range Nm, ∑ _n' ∈ Finset.range Nm, F * F) =
      ((Nm : ℝ) / (Nm' : ℝ)) * F ^ 2 ∧
    ((Nm : ℝ) / (Nm' : ℝ)) * F ^ 2 ≠ F ^ 2 := by
  have hNm_pos : (0 : ℝ) < Nm := Nat.cast_pos.mpr hNm
  have hNm'_pos : (0 : ℝ) < Nm' := Nat.cast_pos.mpr hNm'
  have hNm_ne : (Nm : ℝ) ≠ 0 := ne_of_gt hNm_pos
  have hNm'_ne : (Nm' : ℝ) ≠ 0 := ne_of_gt hNm'_pos
  have hsum : (1 / ((Nm : ℝ) * (Nm' : ℝ))) *
      (∑ _n ∈ Finset.range Nm, ∑ _n' ∈ Finset.range Nm, F * F) =
      ((Nm : ℝ) / (Nm' : ℝ)) * F ^ 2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hNm_ne, hNm'_ne]
  refine ⟨hsum, ?_⟩
  intro heq
  have hF2 : F ^ 2 ≠ 0 := pow_ne_zero 2 hF
  have hratio : (Nm : ℝ) / (Nm' : ℝ) = 1 := by
    have h1 : ((Nm : ℝ) / (Nm' : ℝ)) * F ^ 2 = 1 * F ^ 2 := by rw [one_mul]; exact heq
    exact mul_right_cancel₀ hF2 h1
  have heq_r : (Nm : ℝ) = (Nm' : ℝ) := (div_eq_one_iff_eq hNm'_ne).mp hratio
  exact hne (Nat.cast_injective heq_r)

end QatlibQuantumMeasurement.Papers.LanyonMPS16
