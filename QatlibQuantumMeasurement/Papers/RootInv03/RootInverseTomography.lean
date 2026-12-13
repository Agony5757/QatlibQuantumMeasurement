module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

/-!
# Statistical Inverse Problem: Root Approach (`RootInv03`)

Formalization of Yu. I. Bogdanov, *Statistical Inverse Problem: Root Approach*,
arXiv:quant-ph/0312042v1:

* **Sec. 1 (Eqs. 1–13, pp. 1–4)**:
  - Basis-independent root Fisher information matrix `I_{ij} = 4n (δ_{ij} + c_i c_j / c_0²)` Eq. (3)
    and exact Sherman–Morrison inverse covariance `Σ_{ij} = (1/(4n)) (δ_{ij} - c_i c_j)` Eqs. (4)–(5);
  - Full `(m+1) × (m+1)` state-vector covariance `Σ = (1/(4n)) (I - c cᵀ)` Eqs. (5)–(8) via
    delta-method extension to `c_0`, with exact spectrum (`0` along `c`, `1/(4n)` on `c^⊥`,
    positive semidefiniteness, trace `m/(4n)`);
  - Confidence cone `sin² θ = 1 - (c · ĉ)²` Eqs. (9)–(10), exact root `χ²` identity Eq. (11),
    exact `s = 2` binomial root-form identity Eq. (12) ↔ Eq. (11) and Moivre–Laplace ratio Eq. (13).
* **Sec. 2 (Eqs. 15–24, pp. 5–7)**:
  - Mutually complementing likelihood matrix `R` Eq. (20): Hermiticity, positive semidefiniteness,
    and exact eigenvalue identity `λ = n + m` for every normalized solution `R c = λ c` Eq. (19),
    including the discrete quantum-register specialization Eq. (24).
* **Secs. 3–4 (Eqs. 28–50, pp. 8–12)**:
  - Poisson process Hermitian Fisher matrix `I` Eq. (32), empirical Fisher matrix `J` Eq. (33),
    exact automatic normalization `I c = J c ⟹ ∑ k_ν = ∑ λ_ν t_ν` Eqs. (34)–(36), and complex
    symmetric Fisher matrix `K` Eq. (38);
  - Complete `2s × 2s` real information matrix `H = [[Re(I+K), -Im(I+K)], [Im(I-K), Re(I-K)]]`
    Eq. (42): strict real symmetry, exact equivalence with the complex quadratic form Eq. (37) ↔ Eq. (41),
    exact global gauge null eigenvector `H (i c) = 0` Eq. (39), exact total state information
    `ξᵀ H ξ = 2 n` Eq. (46), and scale invariance of relative informational fluctuation Eqs. (47)–(50).
* **Sec. 5 (Eqs. 51–63, pp. 12–13) & Confirmed Erratum `e001` (Eq. 60)**:
  - Exact quantum Liouville equation `∂ρ/∂t = -(i/ℏ) [H, ρ]` Eq. (63) from harmonic root states
    Eqs. (54) & (62), exact double commutator `[H, [H, X]]_{kj} = ℏ² (ω_k - ω_j)² X_{kj}`
    linking Eq. (58) to `[H, [H, X]] = (ℏ²/m) U'`, and **confirmed erratum `e001`** refuting
    the printed Eq. (60) `(ℏ²/m) [H, [H, x]] = ∂U/∂x`.
-/

namespace QatlibQuantumMeasurement.Papers.RootInv03

/-! ### Part 1: Root Fisher Information Matrix & Inverse Covariance (Sec. 1, Eqs. 1–8) -/

/-- Basis-independent `m × m` root Fisher information matrix `I_{ij} = 4n (δ_{ij} + c_i c_j / c_0²)`
for the `m` free coefficients `c_1, …, c_m` of a real unit state vector `c : Fin (m + 1) → ℝ`
with `c_0 = √(1 - ∑_{i≥1} c_i²)` (Sec. 1, Eq. 3). -/
public noncomputable def rootFisher {m : ℕ} (n : ℝ) (c : Fin (m + 1) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    (4 * n) * ((if i = j then (1 : ℝ) else 0) + c i.succ * c j.succ / (c 0) ^ 2)

/-- Inverse of the `m × m` root Fisher matrix `Σ_{ij} = (1/(4n)) (δ_{ij} - c_i c_j)`
(Sec. 1, Eqs. 4–5). -/
public noncomputable def freeCov {m : ℕ} (n : ℝ) (c : Fin (m + 1) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    (1 / (4 * n)) * ((if i = j then (1 : ℝ) else 0) - c i.succ * c j.succ)

/-- Full `(m + 1) × (m + 1)` state-vector covariance matrix `Σ = (1/(4n)) (I - c cᵀ)`
appending the dependent component `c_0` (Sec. 1, Eqs. 5–7). -/
public noncomputable def fullCov {s : ℕ} (n : ℝ) (c : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => (1 / (4 * n)) * ((if i = j then (1 : ℝ) else 0) - c i * c j)

/-- Pure-state real density matrix `ρ_{ij} = c_i c_j` (Eq. 6). -/
public def realPureDensity {s : ℕ} (c : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => c i * c j

/-- **Sec. 1, Eqs. (3)–(8): Exact Root Fisher Inverse, Delta-Method Extension & Spectrum**:
For any sample size `n > 0` and any real unit state vector `c : Fin (m + 1) → ℝ`
(`∑_k (c k)² = 1`, `c 0 ≠ 0`):
1. `rootFisher n c * freeCov n c = 1` and `freeCov n c * rootFisher n c = 1` (Eqs. 3–5);
2. Delta-method extension to `c_0` (`J_i = -c_i / c_0`):
   - `∑_{i,j} (-c_i/c_0) Σ_{ij} (-c_j/c_0) = (1/(4n))(1 - c_0²) = fullCov n c 0 0`;
   - `∑_j Σ_{ij} (-c_j/c_0) = -(1/(4n)) c_i c_0 = fullCov n c i.succ 0`;
3. `fullCov n c = (1/(4n)) • (1 - realPureDensity c)` (Eq. 7);
4. Exact eigenstructure (Eq. 8, p. 3): `fullCov n c *ᵥ c = 0`, every `v ⊥ c` is an eigenvector
   with eigenvalue `1/(4n)`, `fullCov n c` is symmetric and positive semidefinite, and
   `Tr(fullCov n c) = m / (4n)`. -/
public theorem rootFisher_inverse_and_fullCov_eq3_eq8 {m : ℕ} {n : ℝ} (hn : 0 < n)
    {c : Fin (m + 1) → ℝ} (hc_unit : ∑ k : Fin (m + 1), c k ^ 2 = 1) (hc0 : c 0 ≠ 0) :
    rootFisher n c * freeCov n c = 1 ∧
    freeCov n c * rootFisher n c = 1 ∧
    (∑ i : Fin m, ∑ j : Fin m, (-(c i.succ / c 0)) * freeCov n c i j * (-(c j.succ / c 0)) =
      fullCov n c 0 0) ∧
    (∀ i : Fin m, ∑ j : Fin m, freeCov n c i j * (-(c j.succ / c 0)) = fullCov n c i.succ 0) ∧
    fullCov n c = (1 / (4 * n)) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - realPureDensity c) ∧
    (fullCov n c).mulVec c = 0 ∧
    (∀ v : Fin (m + 1) → ℝ, c ⬝ᵥ v = 0 → (fullCov n c).mulVec v = (1 / (4 * n)) • v) ∧
    (fullCov n c).PosSemidef ∧
    (fullCov n c).trace = (m : ℝ) / (4 * n) := by
  have hsum_tail : ∑ k : Fin m, c k.succ ^ 2 = 1 - c 0 ^ 2 := by
    have hsplit := Fin.sum_univ_succ (fun k : Fin (m + 1) => c k ^ 2)
    linarith
  have h4n : 4 * n ≠ 0 := by linarith
  have hc0_sq : c 0 ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hrf_fc : rootFisher n c * freeCov n c = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin m,
        rootFisher n c i k * freeCov n c k j =
          ((if i = k then (1 : ℝ) else 0) + c i.succ * c k.succ / c 0 ^ 2) *
          ((if k = j then (1 : ℝ) else 0) - c k.succ * c j.succ) := fun k => by
      simp only [rootFisher, freeCov, Matrix.of_apply]
      field_simp [h4n]
    simp_rw [hterm]
    have hexp : ∀ k : Fin m,
        ((if i = k then (1 : ℝ) else 0) + c i.succ * c k.succ / c 0 ^ 2) *
        ((if k = j then (1 : ℝ) else 0) - c k.succ * c j.succ) =
        (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
        (if i = k then c k.succ * c j.succ else 0) +
        (if k = j then c i.succ * c k.succ / c 0 ^ 2 else 0) -
        (c i.succ * c j.succ / c 0 ^ 2) * c k.succ ^ 2 := fun k => by
      split_ifs <;> ring
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_tail,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; field_simp [hc0_sq]; ring
    · simp only [hij, ↓reduceIte]; field_simp [hc0_sq]; ring
  have hfc_rf : freeCov n c * rootFisher n c = 1 := by
    have hsym1 : (rootFisher n c).transpose = rootFisher n c := by
      ext i j; simp [rootFisher, eq_comm, mul_comm]
    have hsym2 : (freeCov n c).transpose = freeCov n c := by
      ext i j; simp [freeCov, eq_comm, mul_comm]
    have ht := congrArg Matrix.transpose hrf_fc
    rw [Matrix.transpose_mul, hsym1, hsym2, Matrix.transpose_one] at ht
    exact ht
  have hdelta00 : ∑ i : Fin m, ∑ j : Fin m,
      (-(c i.succ / c 0)) * freeCov n c i j * (-(c j.succ / c 0)) = fullCov n c 0 0 := by
    have hinner : ∀ i : Fin m,
        ∑ j : Fin m, (-(c i.succ / c 0)) * freeCov n c i j * (-(c j.succ / c 0)) =
          (1 / (4 * n)) * c i.succ ^ 2 := by
      intro i
      have ht : ∀ j : Fin m,
          (-(c i.succ / c 0)) * freeCov n c i j * (-(c j.succ / c 0)) =
            (1 / (4 * n)) * ((if i = j then c i.succ ^ 2 / c 0 ^ 2 else 0) -
              (c i.succ ^ 2 / c 0 ^ 2) * c j.succ ^ 2) := fun j => by
        simp only [freeCov, Matrix.of_apply]
        split_ifs with hij
        · subst hij; field_simp [h4n, hc0]
        · field_simp [h4n, hc0]; ring
      simp only [ht, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_tail]
      field_simp [h4n, hc0_sq]; ring
    simp_rw [hinner, ← Finset.mul_sum, hsum_tail]
    simp only [fullCov, Matrix.of_apply, ↓reduceIte]
    ring
  have hdelta_i0 : ∀ i : Fin m,
      ∑ j : Fin m, freeCov n c i j * (-(c j.succ / c 0)) = fullCov n c i.succ 0 := by
    intro i
    have ht : ∀ j : Fin m,
        freeCov n c i j * (-(c j.succ / c 0)) =
          (1 / (4 * n)) * ((if i = j then -(c i.succ / c 0) else 0) +
            (c i.succ / c 0) * c j.succ ^ 2) := fun j => by
      simp only [freeCov, Matrix.of_apply]
      split_ifs with hij
      · subst hij; field_simp [h4n, hc0]; ring
      · field_simp [h4n, hc0]; ring
    simp only [ht, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_tail]
    simp only [fullCov, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
    field_simp [h4n, hc0]; ring
  have hform : fullCov n c =
      (1 / (4 * n)) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - realPureDensity c) := by
    ext i j
    simp [fullCov, realPureDensity, Matrix.one_apply]
  have hnull : (fullCov n c).mulVec c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, fullCov, Matrix.of_apply, Pi.zero_apply]
    have ht : ∀ j : Fin (m + 1),
        (1 / (4 * n)) * ((if i = j then (1 : ℝ) else 0) - c i * c j) * c j =
          (1 / (4 * n)) * ((if i = j then c j else 0) - c i * c j ^ 2) := fun j => by
      split_ifs <;> ring
    simp only [ht, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hc_unit]
    ring
  have horth : ∀ v : Fin (m + 1) → ℝ, c ⬝ᵥ v = 0 →
      (fullCov n c).mulVec v = (1 / (4 * n)) • v := by
    intro v hv
    ext i
    simp only [Matrix.mulVec, dotProduct, fullCov, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    have ht : ∀ j : Fin (m + 1),
        (1 / (4 * n)) * ((if i = j then (1 : ℝ) else 0) - c i * c j) * v j =
          (1 / (4 * n)) * ((if i = j then v j else 0) - c i * (c j * v j)) := fun j => by
      split_ifs <;> ring
    simp only [ht, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcv : ∑ j : Fin (m + 1), c j * v j = 0 := hv
    rw [hcv]; ring
  have hpsd : (fullCov n c).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [fullCov, eq_comm, mul_comm], fun v => ?_⟩
    have hquad : star v ⬝ᵥ (fullCov n c).mulVec v =
        (1 / (4 * n)) * (∑ i : Fin (m + 1), (v i - (c ⬝ᵥ v) * c i) ^ 2) := by
      have h1 : star v ⬝ᵥ (fullCov n c).mulVec v =
          (1 / (4 * n)) * ((∑ i, v i ^ 2) - (c ⬝ᵥ v) ^ 2) := by
        simp only [dotProduct, Matrix.mulVec, fullCov, Matrix.of_apply, Pi.star_apply, star_trivial]
        have hrow : ∀ i : Fin (m + 1),
            v i * ∑ j : Fin (m + 1), (1 / (4 * n)) * ((if i = j then 1 else 0) - c i * c j) * v j =
              (1 / (4 * n)) * (v i ^ 2 - (v i * c i) * (c ⬝ᵥ v)) := fun i => by
          have ht : ∀ j : Fin (m + 1),
              (1 / (4 * n)) * ((if i = j then (1 : ℝ) else 0) - c i * c j) * v j =
                (1 / (4 * n)) * ((if i = j then v j else 0) - c i * (c j * v j)) := fun j => by
            split_ifs <;> ring
          simp only [ht, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          change v i * ((1 / (4 * n)) * (v i - c i * (c ⬝ᵥ v))) = _
          ring
        simp_rw [hrow, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hcomm : ∑ i : Fin (m + 1), v i * c i = c ⬝ᵥ v := by
          unfold dotProduct; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hcomm, sq]
        rfl
      have h2 : ∑ i : Fin (m + 1), (v i - (c ⬝ᵥ v) * c i) ^ 2 =
          (∑ i, v i ^ 2) - (c ⬝ᵥ v) ^ 2 := by
        have hex : ∀ i : Fin (m + 1), (v i - (c ⬝ᵥ v) * c i) ^ 2 =
            v i ^ 2 - 2 * (c ⬝ᵥ v) * (c i * v i) + (c ⬝ᵥ v) ^ 2 * c i ^ 2 := fun i => by ring
        simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc_unit]
        change (∑ i, v i ^ 2) - 2 * (c ⬝ᵥ v) * (c ⬝ᵥ v) + (c ⬝ᵥ v) ^ 2 * 1 = _
        ring
      rw [h1, h2]
    rw [hquad]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have htr : (fullCov n c).trace = (m : ℝ) / (4 * n) := by
    simp only [Matrix.trace, Matrix.diag_apply, fullCov, Matrix.of_apply, ↓reduceIte,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp_rw [← sq]
    rw [hc_unit]
    push_cast; field_simp [h4n]; ring
  exact ⟨hrf_fc, hfc_rf, hdelta00, hdelta_i0, hform, hnull, horth, hpsd, htr⟩

/-! ### Part 2: Confidence Cone, Root `χ²` Criterion & Root Binomial Approximation (Eqs. 9–13) -/

/-- **Sec. 1, Eqs. (9)–(13): Confidence Cone Geometry, Root `χ²` Identity & Binomial Equivalence**:
1. **Confidence cone geometry (Eqs. 9–10)**: for any unit vector `c` and orthogonal perturbation
   `δ ⊥ c`, the normalized estimate `cHat = (c + δ) / √(1 + ‖δ‖²)` satisfies
   `1 - (c ⬝ᵥ cHat)² = ‖δ‖² / (1 + ‖δ‖²) ≤ ‖δ‖²`;
2. **Root `χ²` identity (Eq. 11)**: for counts `n_i ≥ 0` (`∑ n_i = n > 0`) and probabilities
   `p_i ≥ 0` (`∑ p_i = 1`),
   `4 (n - (∑ √(n_i p_i))²) = 4 n (1 - (∑ √(n_i / n) √p_i)²) ≥ 0`, vanishing iff `n_i = n p_i`
   for all `i`;
3. **Root binomial vs Moivre–Laplace identity (Eqs. 12–13)**: for `s = 2` (`p₁ + p₂ = 1`,
   `n₁ + n₂ = n`), `(2 (√(n₁ p₂) - √(n₂ p₁)))² = 4 (n - (√(n₁ p₁) + √(n₂ p₂))²)` and
   `(2 (√(n₁ p₂) - √(n₂ p₁))) * (√(n₁ p₂) + √(n₂ p₁)) = 2 (n₁ - n p₁)`. -/
public theorem root_confidence_cone_and_chiSq_eq9_eq13 :
    (∀ {s : ℕ} (c δ : Fin s → ℝ), c ⬝ᵥ c = 1 → c ⬝ᵥ δ = 0 →
      let rSq : ℝ := δ ⬝ᵥ δ
      let cHat : Fin s → ℝ := (1 / Real.sqrt (1 + rSq)) • (c + δ)
      cHat ⬝ᵥ cHat = 1 ∧
      1 - (c ⬝ᵥ cHat) ^ 2 = rSq / (1 + rSq) ∧
      1 - (c ⬝ᵥ cHat) ^ 2 ≤ rSq) ∧
    (∀ {s : ℕ} (nv p : Fin s → ℝ),
      (∀ i, 0 ≤ nv i) → (∀ i, 0 ≤ p i) → 0 < ∑ i, nv i → ∑ i, p i = 1 →
      let n := ∑ i, nv i
      4 * (n - (∑ i, Real.sqrt (nv i * p i)) ^ 2) =
        4 * n * (1 - (∑ i, Real.sqrt (nv i / n) * Real.sqrt (p i)) ^ 2) ∧
      0 ≤ 4 * (n - (∑ i, Real.sqrt (nv i * p i)) ^ 2) ∧
      (4 * (n - (∑ i, Real.sqrt (nv i * p i)) ^ 2) = 0 ↔ ∀ i, nv i = n * p i)) ∧
    (∀ {n₁ n₂ p₁ p₂ : ℝ}, 0 ≤ n₁ → 0 ≤ n₂ → 0 ≤ p₁ → 0 ≤ p₂ → p₁ + p₂ = 1 →
      (2 * (Real.sqrt (n₁ * p₂) - Real.sqrt (n₂ * p₁))) ^ 2 =
        4 * ((n₁ + n₂) - (Real.sqrt (n₁ * p₁) + Real.sqrt (n₂ * p₂)) ^ 2) ∧
      (2 * (Real.sqrt (n₁ * p₂) - Real.sqrt (n₂ * p₁))) *
        (Real.sqrt (n₁ * p₂) + Real.sqrt (n₂ * p₁)) =
        2 * (n₁ - (n₁ + n₂) * p₁)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s c δ hcc hcδ rSq cHat
    have hrSq_nn : 0 ≤ rSq := Finset.sum_nonneg fun i _ => mul_self_nonneg (δ i)
    have h1r_pos : 0 < 1 + rSq := by linarith
    have hsq : Real.sqrt (1 + rSq) ^ 2 = 1 + rSq := Real.sq_sqrt h1r_pos.le
    have hsqrt_pos : 0 < Real.sqrt (1 + rSq) := Real.sqrt_pos.mpr h1r_pos
    have hδc : δ ⬝ᵥ c = 0 := by rw [dotProduct_comm]; exact hcδ
    have hnorm : (c + δ) ⬝ᵥ (c + δ) = 1 + rSq := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hcc, hcδ, hδc]
      dsimp only [rSq]; ring
    have hcHat_unit : cHat ⬝ᵥ cHat = 1 := by
      dsimp only [cHat]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnorm]
      field_simp [hsqrt_pos.ne']
      linarith [hsq]
    have hdot : c ⬝ᵥ cHat = 1 / Real.sqrt (1 + rSq) := by
      dsimp only [cHat]
      rw [dotProduct_smul, dotProduct_add, hcc, hcδ, add_zero, smul_eq_mul, mul_one]
    have hsin : 1 - (c ⬝ᵥ cHat) ^ 2 = rSq / (1 + rSq) := by
      rw [hdot, div_pow, one_pow, hsq]
      field_simp [h1r_pos.ne']; ring
    have hle : rSq / (1 + rSq) ≤ rSq := by
      rw [div_le_iff₀ h1r_pos]; nlinarith
    exact ⟨hcHat_unit, hsin, by linarith⟩
  · intro s nv p hnv hp hn_pos hp_sum n
    have hrel : ∑ i : Fin s, Real.sqrt (nv i * p i) =
        Real.sqrt n * ∑ i : Fin s, Real.sqrt (nv i / n) * Real.sqrt (p i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.sqrt_mul (hnv i), Real.sqrt_div (hnv i), ← mul_assoc,
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne']
    have heq1 : 4 * (n - (∑ i, Real.sqrt (nv i * p i)) ^ 2) =
        4 * n * (1 - (∑ i, Real.sqrt (nv i / n) * Real.sqrt (p i)) ^ 2) := by
      rw [hrel, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    have hcs : (∑ i : Fin s, Real.sqrt (nv i * p i)) ^ 2 ≤ n := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s))
        (fun i => Real.sqrt (nv i)) (fun i => Real.sqrt (p i))
      have hl : ∑ i : Fin s, Real.sqrt (nv i) * Real.sqrt (p i) =
          ∑ i : Fin s, Real.sqrt (nv i * p i) :=
        Finset.sum_congr rfl fun i _ => (Real.sqrt_mul (hnv i) (p i)).symm
      have hr1 : ∑ i : Fin s, Real.sqrt (nv i) ^ 2 = n := by
        simp_rw [Real.sq_sqrt (hnv _)]; rfl
      have hr2 : ∑ i : Fin s, Real.sqrt (p i) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (hp _)]; exact hp_sum
      rw [hl, hr1, hr2, mul_one] at h1
      exact h1
    have hiff : 4 * (n - (∑ i, Real.sqrt (nv i * p i)) ^ 2) = 0 ↔ ∀ i, nv i = n * p i := by
      constructor
      · intro h0
        have hsq_eq : (∑ i : Fin s, Real.sqrt (nv i * p i)) ^ 2 = n := by linarith
        have hsum_sq_zero : ∑ i : Fin s, (Real.sqrt (nv i) - Real.sqrt n * Real.sqrt (p i)) ^ 2 = 0 := by
          have hex : ∀ i : Fin s, (Real.sqrt (nv i) - Real.sqrt n * Real.sqrt (p i)) ^ 2 =
              nv i + n * p i - 2 * Real.sqrt n * Real.sqrt (nv i * p i) := fun i => by
            have h1 : Real.sqrt (nv i) ^ 2 = nv i := Real.sq_sqrt (hnv i)
            have h2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
            have h3 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp i)
            have h4 : Real.sqrt (nv i) * Real.sqrt (p i) = Real.sqrt (nv i * p i) :=
              (Real.sqrt_mul (hnv i) (p i)).symm
            calc (Real.sqrt (nv i) - Real.sqrt n * Real.sqrt (p i)) ^ 2
                = Real.sqrt (nv i) ^ 2 + Real.sqrt n ^ 2 * Real.sqrt (p i) ^ 2 -
                    2 * Real.sqrt n * (Real.sqrt (nv i) * Real.sqrt (p i)) := by ring
              _ = nv i + n * p i - 2 * Real.sqrt n * Real.sqrt (nv i * p i) := by rw [h1, h2, h3, h4]
          simp_rw [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
          have hs_nn : 0 ≤ ∑ i : Fin s, Real.sqrt (nv i * p i) :=
            Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
          have hs_eq : ∑ i : Fin s, Real.sqrt (nv i * p i) = Real.sqrt n := by
            nlinarith [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg n]
          rw [hs_eq]
          change n + n * 1 - 2 * Real.sqrt n * Real.sqrt n = 0
          nlinarith [Real.sq_sqrt hn_pos.le]
        intro i
        have hi0 : (Real.sqrt (nv i) - Real.sqrt n * Real.sqrt (p i)) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum_sq_zero i (Finset.mem_univ i)
        have hsqi : Real.sqrt (nv i) = Real.sqrt n * Real.sqrt (p i) := sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
        have h := congrArg (fun x => x ^ 2) hsqi
        rw [Real.sq_sqrt (hnv i), mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (hp i)] at h
        exact h
      · intro heq
        have hterm : ∀ i : Fin s, Real.sqrt (nv i * p i) = Real.sqrt n * p i := fun i => by
          rw [heq i, show n * p i * p i = n * p i ^ 2 by ring,
              Real.sqrt_mul hn_pos.le, Real.sqrt_sq (hp i)]
        simp_rw [hterm, ← Finset.mul_sum, hp_sum, mul_one]
        rw [Real.sq_sqrt hn_pos.le]
        ring
    exact ⟨heq1, by linarith, hiff⟩
  · intro n₁ n₂ p₁ p₂ hn₁ hn₂ hp₁ hp₂ hp12
    have h1 : Real.sqrt (n₁ * p₂) ^ 2 = n₁ * p₂ := Real.sq_sqrt (mul_nonneg hn₁ hp₂)
    have h2 : Real.sqrt (n₂ * p₁) ^ 2 = n₂ * p₁ := Real.sq_sqrt (mul_nonneg hn₂ hp₁)
    have h3 : Real.sqrt (n₁ * p₁) ^ 2 = n₁ * p₁ := Real.sq_sqrt (mul_nonneg hn₁ hp₁)
    have h4 : Real.sqrt (n₂ * p₂) ^ 2 = n₂ * p₂ := Real.sq_sqrt (mul_nonneg hn₂ hp₂)
    have hcross : Real.sqrt (n₁ * p₂) * Real.sqrt (n₂ * p₁) =
        Real.sqrt (n₁ * p₁) * Real.sqrt (n₂ * p₂) := by
      rw [← Real.sqrt_mul (mul_nonneg hn₁ hp₂), ← Real.sqrt_mul (mul_nonneg hn₁ hp₁)]
      congr 1; ring
    constructor
    · nlinarith
    · nlinarith

/-! ### Part 3: Mutually Complementing Likelihood Matrix `R` (Sec. 2, Eqs. 15–24) -/

/-- Combined likelihood matrix `R_{ij} = ∑_k ϕ_i(x_k)* ϕ_j(x_k) / P(x_k) + ∑_l ϕ̃_i(p_l)* ϕ̃_j(p_l) / P̃(p_l)`
for `n` coordinate-space and `m` momentum-space observations (Sec. 2, Eq. 20). -/
public noncomputable def complementR {s n m : ℕ}
    (φ : Fin n → Fin s → ℂ) (φt : Fin m → Fin s → ℂ) (c : Fin s → ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun i j =>
    (∑ k : Fin n, star (φ k i) * φ k j / ((Complex.normSq (∑ r, c r * φ k r) : ℝ) : ℂ)) +
    (∑ l : Fin m, star (φt l i) * φt l j / ((Complex.normSq (∑ r, c r * φt l r) : ℝ) : ℂ))

/-- **Sec. 2, Eqs. (19)–(24): Mutually Complementing Likelihood Matrix & Eigenvalue `λ = n + m`**:
For any normalized state vector `c : Fin s → ℂ` (`∑ |c_i|² = 1`) and any sample evaluations
`φ, φt` with strictly positive Born densities `P(x_k) > 0, P̃(p_l) > 0`:
1. `complementR φ φt c` is Hermitian and positive semidefinite;
2. `star c ⬝ᵥ (complementR φ φt c *ᵥ c) = (n + m : ℂ)`, hence every normalized solution of
   the likelihood equation `R c = λ c` (Eq. 19) has eigenvalue `λ = n + m`;
3. **Quantum-register specialization (Eqs. 21–24)**: for unitary `U` (`U† U = 1`), `c̃ = U *ᵥ c`,
   counts `n_i, m_j` with `c_i ≠ 0, c̃_j ≠ 0`, any solution of Eq. (24) satisfies
   `∑_i n_i + ∑_j m_j = (∑_i n_i + ∑_j m_j) * ∑_i |c_i|²` (and `∑ |c_i|² = 1` whenever total counts > 0). -/
public theorem complementR_eigenvalue_and_register_eq19_eq24 {s n m : ℕ}
    (φ : Fin n → Fin s → ℂ) (φt : Fin m → Fin s → ℂ) (c : Fin s → ℂ)
    (hc_unit : star c ⬝ᵥ c = 1)
    (hP : ∀ k : Fin n, 0 < Complex.normSq (∑ r, c r * φ k r))
    (hPt : ∀ l : Fin m, 0 < Complex.normSq (∑ r, c r * φt l r)) :
    (complementR φ φt c).IsHermitian ∧
    (complementR φ φt c).PosSemidef ∧
    star c ⬝ᵥ (complementR φ φt c).mulVec c = ((n + m : ℕ) : ℂ) ∧
    (∀ lam : ℂ, (complementR φ φt c).mulVec c = lam • c → lam = ((n + m : ℕ) : ℂ)) ∧
    (∀ (U : Matrix (Fin s) (Fin s) ℂ) (nv mv : Fin s → ℝ) (c0 : Fin s → ℂ),
      (∀ i, c0 i ≠ 0) → (∀ j, (U.mulVec c0) j ≠ 0) →
      (∀ i, ((nv i : ℂ) / star (c0 i) + ∑ j, (mv j : ℂ) * star (U j i) / star ((U.mulVec c0) j)) =
        (((∑ i, nv i) + (∑ j, mv j) : ℝ) : ℂ) * c0 i) →
      (((∑ i, nv i) + (∑ j, mv j) : ℝ) : ℂ) * (star c0 ⬝ᵥ c0) =
        (((∑ i, nv i) + (∑ j, mv j) : ℝ) : ℂ)) := by
  have hherm : (complementR φ φt c).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, complementR, Matrix.of_apply,
      map_add, map_sum, map_div₀, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
  have hquad_gen : ∀ v : Fin s → ℂ,
      star v ⬝ᵥ (complementR φ φt c).mulVec v =
        (∑ k : Fin n, ((Complex.normSq (∑ j, v j * φ k j) : ℝ) : ℂ) /
          ((Complex.normSq (∑ r, c r * φ k r) : ℝ) : ℂ)) +
        (∑ l : Fin m, ((Complex.normSq (∑ j, v j * φt l j) : ℝ) : ℂ) /
          ((Complex.normSq (∑ r, c r * φt l r) : ℝ) : ℂ)) := by
    intro v
    have hrank1 : ∀ (w : Fin s → ℂ) (den : ℂ),
        ∑ i : Fin s, star (v i) * ∑ j : Fin s, (star (w i) * w j / den) * v j =
          ((Complex.normSq (∑ j, v j * w j) : ℝ) : ℂ) / den := by
      intro w den
      have h1 : ∑ i : Fin s, star (v i) * ∑ j : Fin s, (star (w i) * w j / den) * v j =
          (∑ i : Fin s, star (v i * w i)) * (∑ j : Fin s, v j * w j) / den := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul]; ring
      rw [h1]
      simp_rw [Complex.star_def]
      rw [← map_sum, mul_comm, Complex.mul_conj]
    simp only [dotProduct, Matrix.mulVec, complementR, Matrix.of_apply, Pi.star_apply]
    have hsplit : ∀ i : Fin s,
        star (v i) * ∑ j : Fin s,
            ((∑ k : Fin n, star (φ k i) * φ k j / ((Complex.normSq (∑ r, c r * φ k r) : ℝ) : ℂ)) +
             (∑ l : Fin m, star (φt l i) * φt l j / ((Complex.normSq (∑ r, c r * φt l r) : ℝ) : ℂ))) * v j =
          (∑ k : Fin n, star (v i) * ∑ j : Fin s, (star (φ k i) * φ k j /
            ((Complex.normSq (∑ r, c r * φ k r) : ℝ) : ℂ)) * v j) +
          (∑ l : Fin m, star (v i) * ∑ j : Fin s, (star (φt l i) * φt l j /
            ((Complex.normSq (∑ r, c r * φt l r) : ℝ) : ℂ)) * v j) := fun i => by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => hrank1 (φ k) _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => hrank1 (φt l) _
  have hpsd : (complementR φ φt c).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun v => ?_⟩
    rw [hquad_gen v]
    have hre : (∑ k : Fin n, ((Complex.normSq (∑ j, v j * φ k j) : ℝ) : ℂ) /
          ((Complex.normSq (∑ r, c r * φ k r) : ℝ) : ℂ)) +
        (∑ l : Fin m, ((Complex.normSq (∑ j, v j * φt l j) : ℝ) : ℂ) /
          ((Complex.normSq (∑ r, c r * φt l r) : ℝ) : ℂ)) =
        (((∑ k : Fin n, Complex.normSq (∑ j, v j * φ k j) / Complex.normSq (∑ r, c r * φ k r)) +
          (∑ l : Fin m, Complex.normSq (∑ j, v j * φt l j) / Complex.normSq (∑ r, c r * φt l r)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hre]
    exact Complex.nonneg_iff.mpr ⟨by
      simpa using add_nonneg
        (Finset.sum_nonneg fun k _ => div_nonneg (Complex.normSq_nonneg _) (hP k).le)
        (Finset.sum_nonneg fun l _ => div_nonneg (Complex.normSq_nonneg _) (hPt l).le), by simp⟩
  have hray : star c ⬝ᵥ (complementR φ φt c).mulVec c = ((n + m : ℕ) : ℂ) := by
    rw [hquad_gen c]
    have h1 : ∀ k : Fin n, ((Complex.normSq (∑ j, c j * φ k j) : ℝ) : ℂ) /
        ((Complex.normSq (∑ r, c r * φ k r) : ℝ) : ℂ) = 1 := fun k =>
      div_self (by exact_mod_cast (hP k).ne')
    have h2 : ∀ l : Fin m, ((Complex.normSq (∑ j, c j * φt l j) : ℝ) : ℂ) /
        ((Complex.normSq (∑ r, c r * φt l r) : ℝ) : ℂ) = 1 := fun l =>
      div_self (by exact_mod_cast (hPt l).ne')
    simp_rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  have heig : ∀ lam : ℂ, (complementR φ φt c).mulVec c = lam • c → lam = ((n + m : ℕ) : ℂ) := by
    intro lam hlam
    have h := congrArg (fun v => star c ⬝ᵥ v) hlam
    rw [hray, dotProduct_smul, hc_unit, smul_eq_mul, mul_one] at h
    exact h.symm
  have hreg : ∀ (U : Matrix (Fin s) (Fin s) ℂ) (nv mv : Fin s → ℝ) (c0 : Fin s → ℂ),
      (∀ i, c0 i ≠ 0) → (∀ j, (U.mulVec c0) j ≠ 0) →
      (∀ i, ((nv i : ℂ) / star (c0 i) + ∑ j, (mv j : ℂ) * star (U j i) / star ((U.mulVec c0) j)) =
        (((∑ i, nv i) + (∑ j, mv j) : ℝ) : ℂ) * c0 i) →
      (((∑ i, nv i) + (∑ j, mv j) : ℝ) : ℂ) * (star c0 ⬝ᵥ c0) =
        (((∑ i, nv i) + (∑ j, mv j) : ℝ) : ℂ) := by
    intro U nv mv c0 hc0 hUc0 heq
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      congrArg (fun z => star (c0 i) * z) (heq i)
    have hrhs : ∑ i : Fin s, star (c0 i) * ((((∑ i, nv i) + (∑ j, mv j) : ℝ) : ℂ) * c0 i) =
        (((∑ i, nv i) + (∑ j, mv j) : ℝ) : ℂ) * (star c0 ⬝ᵥ c0) := by
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.star_apply]; ring
    have hlhs : ∑ i : Fin s, star (c0 i) *
        ((nv i : ℂ) / star (c0 i) + ∑ j, (mv j : ℂ) * star (U j i) / star ((U.mulVec c0) j)) =
        (((∑ i, nv i) + (∑ j, mv j) : ℝ) : ℂ) := by
      have hterm1 : ∀ i : Fin s, star (c0 i) * ((nv i : ℂ) / star (c0 i)) = (nv i : ℂ) := fun i =>
        mul_div_cancel₀ _ (star_ne_zero.mpr (hc0 i))
      simp_rw [mul_add, hterm1, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hterm2 : ∀ j : Fin s,
          ∑ i : Fin s, star (c0 i) * ((mv j : ℂ) * star (U j i) / star ((U.mulVec c0) j)) = (mv j : ℂ) := by
        intro j
        have hfac : ∑ i : Fin s, star (c0 i) * ((mv j : ℂ) * star (U j i) / star ((U.mulVec c0) j)) =
            (mv j : ℂ) * (∑ i : Fin s, star (U j i * c0 i)) / star ((U.mulVec c0) j) := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by rw [star_mul]; ring
        rw [hfac]
        simp_rw [Complex.star_def]
        rw [← map_sum]
        have hmul : ∑ i : Fin s, U j i * c0 i = (U.mulVec c0) j := rfl
        rw [hmul, mul_div_cancel_right₀ _ ((map_ne_zero _).mpr (hUc0 j))]
      simp_rw [hterm2]
      push_cast; rfl
    rw [← hrhs, ← hsum, hlhs]
  exact ⟨hherm, hpsd, hray, heig, hreg⟩

/-! ### Part 4: Poisson Process Matrices `I, J, K` & Complete Real Information Matrix `H` (Eqs. 32–50) -/

/-- Hermitian Fisher information matrix `I_{js} = ∑_ν t_ν X_{νj}* X_{νs}` (Sec. 3, Eq. 32). -/
public def poissonFisherI {M s : ℕ} (X : Matrix (Fin M) (Fin s) ℂ) (t : Fin M → ℝ) :
    Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun j r => ∑ ν : Fin M, (t ν : ℂ) * star (X ν j) * X ν r

/-- Empirical Fisher information matrix `J_{js} = ∑_ν (k_ν / |M_ν|²) X_{νj}* X_{νs}`
(Sec. 3, Eq. 33). -/
public noncomputable def poissonEmpiricalJ {M s : ℕ}
    (X : Matrix (Fin M) (Fin s) ℂ) (k : Fin M → ℝ) (c : Fin s → ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun j r =>
    ∑ ν : Fin M, ((k ν / Complex.normSq ((X.mulVec c) ν) : ℝ) : ℂ) * star (X ν j) * X ν r

/-- Complex symmetric Fisher information matrix `K_{js} = ∑_ν (k_ν / M_ν²) X_{νj} X_{νs}`
(Sec. 4, Eq. 38). -/
public noncomputable def poissonSymK {M s : ℕ}
    (X : Matrix (Fin M) (Fin s) ℂ) (k : Fin M → ℝ) (c : Fin s → ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun j r =>
    ∑ ν : Fin M, ((k ν : ℂ) / ((X.mulVec c) ν) ^ 2) * X ν j * X ν r

/-- Real embedding `ℂ^s → ℝ^{s ⊕ s}` sending `v` to `(Re v, Im v)` (Eqs. 40 & 45). -/
public def realEmbed {s : ℕ} (v : Fin s → ℂ) : Fin s ⊕ Fin s → ℝ :=
  Sum.elim (fun i => (v i).re) (fun i => (v i).im)

/-- Complete `2s × 2s` real information matrix
`H = [[Re(I + K), -Im(I + K)], [Im(I - K), Re(I - K)]]` (Sec. 4, Eq. 42). -/
public def completeInfoH {s : ℕ} (I K : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun j r => (I j r + K j r).re)
    (Matrix.of fun j r => -(I j r + K j r).im)
    (Matrix.of fun j r => (I j r - K j r).im)
    (Matrix.of fun j r => (I j r - K j r).re)

/-- **Sec. 3–4, Eqs. (32)–(50): Poisson Likelihood Equation, Automatic Normalization,
Complete Information Matrix `H`, Global Gauge Null Mode & Total Information `ξᵀ H ξ = 2n`**:
For any instrumental matrix `X`, exposures `t_ν ≥ 0`, counts `k_ν`, and state vector `c`
with nonvanishing process amplitudes `M_ν = (X *ᵥ c)_ν ≠ 0`:
1. `I` is Hermitian and positive semidefinite; `K` is complex symmetric (`Kᵀ = K`);
2. **Automatic normalization (Eqs. 34–36)**: `I *ᵥ c = J *ᵥ c ⟹ ∑_ν k_ν = ∑_ν t_ν |M_ν|²`;
3. **Complete information matrix `H` (Eq. 42)** is strictly real symmetric (`Hᵀ = H`);
4. **Exact quadratic-form identity (Eq. 37 ↔ Eq. 41)**: for every complex fluctuation `δc`,
   `realEmbed δc ⬝ᵥ (H *ᵥ realEmbed δc) = ((1/2) (δc ⬝ᵥ K δc + star δc ⬝ᵥ (K.map star *ᵥ star δc)) + star δc ⬝ᵥ I δc).re`;
5. **Exact global gauge null eigenvector (Eq. 39)**: at any stationary point `I *ᵥ c = J *ᵥ c`,
   for every real `ε`, `H *ᵥ realEmbed ((Complex.I * ε) • c) = 0` and its quadratic form vanishes;
6. **Exact total state information (Eq. 46)**: at any stationary point `I *ᵥ c = J *ᵥ c`,
   `realEmbed c ⬝ᵥ (H *ᵥ realEmbed c) = 2 * ∑_ν k_ν`;
7. **Scale invariance (Eqs. 47–49)**: scaling `c ↦ α c` and `δc ↦ α δc` (`α ≠ 0`) leaves
   `(δξ ⬝ᵥ H δξ) / (ξ ⬝ᵥ H ξ)` unchanged. -/
public theorem poisson_completeInfoH_eq32_eq50 {M s : ℕ}
    (X : Matrix (Fin M) (Fin s) ℂ) (t k : Fin M → ℝ) (ht : ∀ ν, 0 ≤ t ν)
    (c : Fin s → ℂ) (hM : ∀ ν : Fin M, (X.mulVec c) ν ≠ 0) :
    let I := poissonFisherI X t
    let J := poissonEmpiricalJ X k c
    let K := poissonSymK X k c
    let H := completeInfoH I K
    I.IsHermitian ∧
    I.PosSemidef ∧
    K.transpose = K ∧
    H.transpose = H ∧
    (I.mulVec c = J.mulVec c → ∑ ν : Fin M, k ν = ∑ ν : Fin M, t ν * Complex.normSq ((X.mulVec c) ν)) ∧
    (∀ δc : Fin s → ℂ,
      realEmbed δc ⬝ᵥ H.mulVec (realEmbed δc) =
        ((1 / 2 : ℂ) * (δc ⬝ᵥ K.mulVec δc + star δc ⬝ᵥ (K.map star).mulVec (star δc)) +
          star δc ⬝ᵥ I.mulVec δc).re) ∧
    (I.mulVec c = J.mulVec c →
      (∀ ε : ℝ, H.mulVec (realEmbed (((ε : ℂ) * Complex.I) • c)) = 0 ∧
        realEmbed (((ε : ℂ) * Complex.I) • c) ⬝ᵥ H.mulVec (realEmbed (((ε : ℂ) * Complex.I) • c)) = 0) ∧
      realEmbed c ⬝ᵥ H.mulVec (realEmbed c) = 2 * ∑ ν : Fin M, k ν) ∧
    (∀ (δc : Fin s → ℂ) {α : ℝ}, α ≠ 0 →
      (realEmbed ((α : ℂ) • δc) ⬝ᵥ H.mulVec (realEmbed ((α : ℂ) • δc))) /
        (realEmbed ((α : ℂ) • c) ⬝ᵥ H.mulVec (realEmbed ((α : ℂ) • c))) =
      (realEmbed δc ⬝ᵥ H.mulVec (realEmbed δc)) /
        (realEmbed c ⬝ᵥ H.mulVec (realEmbed c))) := by
  intro I J K H
  have hIherm : I.IsHermitian := by
    ext j r
    simp only [Matrix.conjTranspose_apply, I, poissonFisherI, Matrix.of_apply,
      map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    refine Finset.sum_congr rfl fun ν _ => by ring
  have hIquad : ∀ v : Fin s → ℂ,
      star v ⬝ᵥ I.mulVec v =
        ((∑ ν : Fin M, t ν * Complex.normSq ((X.mulVec v) ν) : ℝ) : ℂ) := by
    intro v
    have hswap : star v ⬝ᵥ I.mulVec v =
        ∑ ν : Fin M, (t ν : ℂ) * ((∑ j : Fin s, star (X ν j * v j)) * (∑ r : Fin s, X ν r * v r)) := by
      simp only [dotProduct, Matrix.mulVec, I, poissonFisherI, Matrix.of_apply, Pi.star_apply]
      have h1 : ∀ j : Fin s,
          star (v j) * ∑ r : Fin s, (∑ ν : Fin M, (t ν : ℂ) * star (X ν j) * X ν r) * v r =
            ∑ ν : Fin M, (t ν : ℂ) * (star (X ν j * v j) * ∑ r : Fin s, X ν r * v r) := fun j => by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [star_mul]; ring
      simp_rw [h1]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun ν _ => by rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hswap]
    push_cast
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp_rw [Complex.star_def]
    rw [← map_sum, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj]
    rfl
  have hIpsd : I.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hIherm, fun v => ?_⟩
    rw [hIquad v]
    exact Complex.nonneg_iff.mpr
      ⟨by simpa using Finset.sum_nonneg fun ν _ => mul_nonneg (ht ν) (Complex.normSq_nonneg _), by simp⟩
  have hKsym : K.transpose = K := by
    ext j r; simp only [Matrix.transpose_apply, K, poissonSymK, Matrix.of_apply]
    refine Finset.sum_congr rfl fun ν _ => by ring
  have hI_re_sym : ∀ j r, (I r j).re = (I j r).re := fun j r => by
    have h := congrArg Complex.re (congrFun (congrFun hIherm j) r)
    simpa [Matrix.conjTranspose_apply] using h
  have hI_im_skew : ∀ j r, (I r j).im = -(I j r).im := fun j r => by
    have h := congrArg Complex.im (congrFun (congrFun hIherm j) r)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have hK_re_sym : ∀ j r, (K r j).re = (K j r).re := fun j r =>
    congrArg Complex.re (congrFun (congrFun hKsym j) r)
  have hK_im_sym : ∀ j r, (K r j).im = (K j r).im := fun j r =>
    congrArg Complex.im (congrFun (congrFun hKsym j) r)
  have hHsym : H.transpose = H := by
    ext a b
    cases a with
    | inl j =>
      cases b with
      | inl r =>
        simp [H, completeInfoH, hI_re_sym j r, hK_re_sym j r]
      | inr r =>
        simp [H, completeInfoH, hI_im_skew j r, hK_im_sym j r]; ring
    | inr j =>
      cases b with
      | inl r =>
        simp [H, completeInfoH, hI_im_skew j r, hK_im_sym j r]; ring
      | inr r =>
        simp [H, completeInfoH, hI_re_sym j r, hK_re_sym j r]
  have hJquad : star c ⬝ᵥ J.mulVec c = ((∑ ν : Fin M, k ν : ℝ) : ℂ) := by
    have hswap : star c ⬝ᵥ J.mulVec c =
        ∑ ν : Fin M, ((k ν / Complex.normSq ((X.mulVec c) ν) : ℝ) : ℂ) *
          ((∑ j : Fin s, star (X ν j * c j)) * (∑ r : Fin s, X ν r * c r)) := by
      simp only [dotProduct, Matrix.mulVec, J, poissonEmpiricalJ, Matrix.of_apply, Pi.star_apply]
      have h1 : ∀ j : Fin s,
          star (c j) * ∑ r : Fin s,
            (∑ ν : Fin M, ((k ν / Complex.normSq (∑ x, X ν x * c x) : ℝ) : ℂ) * star (X ν j) * X ν r) * c r =
            ∑ ν : Fin M, ((k ν / Complex.normSq (∑ x, X ν x * c x) : ℝ) : ℂ) *
              (star (X ν j * c j) * ∑ r : Fin s, X ν r * c r) := fun j => by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [star_mul]; ring
      simp_rw [h1]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun ν _ => by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hswap]
    push_cast
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp_rw [Complex.star_def]
    rw [← map_sum, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj]
    have hns_pos : 0 < Complex.normSq ((X.mulVec c) ν) := Complex.normSq_pos.mpr (hM ν)
    have hns_ne : ((Complex.normSq ((X.mulVec c) ν) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hns_pos.ne'
    change ((k ν : ℂ) / ((Complex.normSq ((X.mulVec c) ν) : ℝ) : ℂ)) *
      ((Complex.normSq ((X.mulVec c) ν) : ℝ) : ℂ) = (k ν : ℂ)
    exact div_mul_cancel₀ _ hns_ne
  have hnorm : I.mulVec c = J.mulVec c →
      ∑ ν : Fin M, k ν = ∑ ν : Fin M, t ν * Complex.normSq ((X.mulVec c) ν) := by
    intro hIJ
    have h := congrArg (fun v => star c ⬝ᵥ v) hIJ
    rw [hIquad c, hJquad] at h
    exact (Complex.ofReal_inj.mp h).symm
  have hre_dot : ∀ u v : Fin s → ℂ,
      realEmbed u ⬝ᵥ realEmbed v = (star u ⬝ᵥ v).re := fun u v => by
    simp only [dotProduct, realEmbed, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hHmul : ∀ w : Fin s → ℂ,
      H.mulVec (realEmbed w) =
        realEmbed (I.mulVec w + (K.map star).mulVec (star w)) := by
    intro w
    ext a
    cases a with
    | inl j =>
      simp only [H, completeInfoH, realEmbed, Matrix.mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply, Pi.add_apply, Matrix.map_apply, Pi.star_apply, Complex.add_re,
        Complex.add_im, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    | inr j =>
      simp only [H, completeInfoH, realEmbed, Matrix.mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Pi.add_apply, Matrix.map_apply, Pi.star_apply, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
  have hquad_eq : ∀ δc : Fin s → ℂ,
      realEmbed δc ⬝ᵥ H.mulVec (realEmbed δc) =
        ((1 / 2 : ℂ) * (δc ⬝ᵥ K.mulVec δc + star δc ⬝ᵥ (K.map star).mulVec (star δc)) +
          star δc ⬝ᵥ I.mulVec δc).re := by
    intro δc
    rw [hHmul δc, hre_dot, dotProduct_add, Complex.add_re]
    have hconjK : star (δc ⬝ᵥ K.mulVec δc) = star δc ⬝ᵥ (K.map star).mulVec (star δc) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
        Complex.star_def, map_sum, map_mul]
    have hreK : ((1 / 2 : ℂ) * (δc ⬝ᵥ K.mulVec δc + star δc ⬝ᵥ (K.map star).mulVec (star δc))).re =
        (star δc ⬝ᵥ (K.map star).mulVec (star δc)).re := by
      rw [← hconjK, Complex.star_def, Complex.add_conj]
      simp
    rw [Complex.add_re, hreK, add_comm]
  have hKstar_c : (K.map star).mulVec (star c) = J.mulVec c := by
    ext j
    have hswap : ((K.map star).mulVec (star c)) j =
        ∑ ν : Fin M, ((k ν : ℂ) / (starRingEnd ℂ ((X.mulVec c) ν)) ^ 2) *
          starRingEnd ℂ (X ν j) * (∑ r : Fin s, starRingEnd ℂ (X ν r * c r)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply,
        K, poissonSymK, Matrix.of_apply, map_sum, map_mul, map_div₀,
        Complex.star_def, Complex.conj_ofReal, map_pow]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun ν _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    have hswapJ : (J.mulVec c) j =
        ∑ ν : Fin M, ((k ν / Complex.normSq ((X.mulVec c) ν) : ℝ) : ℂ) *
          starRingEnd ℂ (X ν j) * (X.mulVec c) ν := by
      simp only [Matrix.mulVec, dotProduct, J, poissonEmpiricalJ, Matrix.of_apply, Complex.star_def]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun ν _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hswap, hswapJ]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← map_sum]
    have hMν : (X.mulVec c) ν ≠ 0 := hM ν
    have hMν_conj : starRingEnd ℂ ((X.mulVec c) ν) ≠ 0 := (map_ne_zero _).mpr hMν
    have hns : ((Complex.normSq ((X.mulVec c) ν) : ℝ) : ℂ) =
        (X.mulVec c) ν * starRingEnd ℂ ((X.mulVec c) ν) := (Complex.mul_conj _).symm
    push_cast
    change ((k ν : ℂ) / (starRingEnd ℂ ((X.mulVec c) ν)) ^ 2) * starRingEnd ℂ (X ν j) *
        starRingEnd ℂ ((X.mulVec c) ν) =
      ((k ν : ℂ) / ((Complex.normSq ((X.mulVec c) ν) : ℝ) : ℂ)) * starRingEnd ℂ (X ν j) * (X.mulVec c) ν
    rw [hns]
    field_simp [hMν, hMν_conj]
  have hstat : I.mulVec c = J.mulVec c →
      (∀ ε : ℝ, H.mulVec (realEmbed (((ε : ℂ) * Complex.I) • c)) = 0 ∧
        realEmbed (((ε : ℂ) * Complex.I) • c) ⬝ᵥ H.mulVec (realEmbed (((ε : ℂ) * Complex.I) • c)) = 0) ∧
      realEmbed c ⬝ᵥ H.mulVec (realEmbed c) = 2 * ∑ ν : Fin M, k ν := by
    intro hIJ
    refine ⟨fun ε => ?_, ?_⟩
    · have hmul0 : H.mulVec (realEmbed (((ε : ℂ) * Complex.I) • c)) = 0 := by
        rw [hHmul]
        have hst : star (((ε : ℂ) * Complex.I) • c) = (-((ε : ℂ) * Complex.I)) • star c := by
          ext i
          simp
        rw [Matrix.mulVec_smul, hst, Matrix.mulVec_smul, hKstar_c, ← hIJ, neg_smul, add_neg_cancel]
        ext a; cases a <;> simp [realEmbed]
      exact ⟨hmul0, by rw [hmul0, dotProduct_zero]⟩
    · rw [hHmul c, hKstar_c, ← hIJ]
      rw [hre_dot, dotProduct_add, hIJ, hJquad]
      simp [two_mul]
  have hscale : ∀ (δc : Fin s → ℂ) {α : ℝ}, α ≠ 0 →
      (realEmbed ((α : ℂ) • δc) ⬝ᵥ H.mulVec (realEmbed ((α : ℂ) • δc))) /
        (realEmbed ((α : ℂ) • c) ⬝ᵥ H.mulVec (realEmbed ((α : ℂ) • c))) =
      (realEmbed δc ⬝ᵥ H.mulVec (realEmbed δc)) /
        (realEmbed c ⬝ᵥ H.mulVec (realEmbed c)) := by
    intro δc α hα
    have hsm : ∀ v : Fin s → ℂ, realEmbed ((α : ℂ) • v) = α • realEmbed v := fun v => by
      ext a; cases a <;> simp [realEmbed]
    rw [hsm δc, hsm c, Matrix.mulVec_smul, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hα2 : α * α ≠ 0 := mul_ne_zero hα hα
    rw [← mul_assoc, ← mul_assoc]
    exact mul_div_mul_left _ _ hα2
  exact ⟨hIherm, hIpsd, hKsym, hHsym, hnorm, hquad_eq, hstat, hscale⟩

/-! ### Part 5: Root Dynamics, Quantum Liouville Equation (Eqs. 51–63) & Erratum `e001` -/

/-- Harmonic root-expansion density matrix `ρ_{jk}(t) = ∑_l c_j^{(l0)} c_k^{(l0)*} e^{-i(ω_j - ω_k)t}`
(Sec. 5, Eqs. 54 & 62). -/
public noncomputable def harmonicDensity {s L : ℕ}
    (c0 : Fin L → Fin s → ℂ) (ω : Fin s → ℝ) (t : ℝ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun j k =>
    (∑ l : Fin L, c0 l j * star (c0 l k)) *
      Complex.exp (-Complex.I * (((ω j - ω k : ℝ) : ℂ) * (t : ℂ)))

/-- Diagonal energy-eigenbasis Hamiltonian `H_{jk} = ℏ ω_j δ_{jk}` (Eq. 59). -/
public def diagHamiltonian {s : ℕ} (hbar : ℝ) (ω : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.diagonal fun j => ((hbar * ω j : ℝ) : ℂ)

/-- **Sec. 5, Eqs. (58)–(63): Quantum Liouville Equation & Double-Commutator Dynamics**:
For any `ℏ ≠ 0`, frequencies `ω : Fin s → ℝ`, and initial amplitudes `c0`:
1. **Quantum Liouville equation (Eq. 63)**: every entry of `harmonicDensity c0 ω t` satisfies
   `HasDerivAt (fun t => ρ t j k) (-(i/ℏ) * (H * ρ t - ρ t * H) j k) t`;
2. **Double-commutator identity (Eq. 58 → repaired Eq. 60)**: for any `s × s` matrix `X`,
   `[H, [H, X]]_{kj} = ℏ² (ω_k - ω_j)² X_{kj}`, so `m (ω_j - ω_k)² X_{kj} = U'_{kj}` (Eq. 58)
   is equivalent to **`[H, [H, X]] = (ℏ² / m) • U'`** (with `ℏ² / m` on the RHS). -/
public theorem root_liouville_and_double_commutator_eq58_eq63 {s L : ℕ}
    {hbar m : ℝ} (hhbar : hbar ≠ 0) (hm : m ≠ 0)
    (c0 : Fin L → Fin s → ℂ) (ω : Fin s → ℝ) :
    let H := diagHamiltonian hbar ω
    (∀ (t : ℝ) (j k : Fin s),
      HasDerivAt (fun τ => harmonicDensity c0 ω τ j k)
        (-(Complex.I / (hbar : ℂ)) * (H * harmonicDensity c0 ω t - harmonicDensity c0 ω t * H) j k) t) ∧
    (∀ (X : Matrix (Fin s) (Fin s) ℂ) (k j : Fin s),
      (H * (H * X - X * H) - (H * X - X * H) * H) k j =
        (((hbar ^ 2 * (ω k - ω j) ^ 2 : ℝ) : ℂ)) * X k j) ∧
    (∀ (X dU : Matrix (Fin s) (Fin s) ℂ),
      (∀ k j, (((m * (ω j - ω k) ^ 2 : ℝ) : ℂ)) * X k j = dU k j) →
      H * (H * X - X * H) - (H * X - X * H) * H = (((hbar ^ 2 / m : ℝ) : ℂ)) • dU) := by
  intro H
  have hhc : (hbar : ℂ) ≠ 0 := by exact_mod_cast hhbar
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hliouv : ∀ (t : ℝ) (j k : Fin s),
      HasDerivAt (fun τ => harmonicDensity c0 ω τ j k)
        (-(Complex.I / (hbar : ℂ)) * (H * harmonicDensity c0 ω t - harmonicDensity c0 ω t * H) j k) t := by
    intro t j k
    set A : ℂ := ∑ l : Fin L, c0 l j * star (c0 l k)
    set α : ℂ := -Complex.I * ((ω j - ω k : ℝ) : ℂ)
    have hfun : (fun τ : ℝ => harmonicDensity c0 ω τ j k) =
        fun τ : ℝ => A * Complex.exp (α * (τ : ℂ)) := by
      ext τ; simp [harmonicDensity, A, α, mul_assoc]
    rw [hfun]
    have hd1 : HasDerivAt (fun τ : ℝ => α * (τ : ℂ)) α t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul α
    have hd2 : HasDerivAt (fun τ : ℝ => A * Complex.exp (α * (τ : ℂ)))
        (A * (Complex.exp (α * (t : ℂ)) * α)) t := hd1.cexp.const_mul A
    convert hd2 using 1
    simp only [Matrix.sub_apply, H, diagHamiltonian, Matrix.diagonal_mul, Matrix.mul_diagonal,
      harmonicDensity, Matrix.of_apply, A, α]
    push_cast
    field_simp [hhc]
  have hcomm : ∀ (X : Matrix (Fin s) (Fin s) ℂ) (k j : Fin s),
      (H * (H * X - X * H) - (H * X - X * H) * H) k j =
        (((hbar ^ 2 * (ω k - ω j) ^ 2 : ℝ) : ℂ)) * X k j := by
    intro X k j
    simp only [Matrix.sub_apply, H, diagHamiltonian, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast; ring
  have heq60 : ∀ (X dU : Matrix (Fin s) (Fin s) ℂ),
      (∀ k j, (((m * (ω j - ω k) ^ 2 : ℝ) : ℂ)) * X k j = dU k j) →
      H * (H * X - X * H) - (H * X - X * H) * H = (((hbar ^ 2 / m : ℝ) : ℂ)) • dU := by
    intro X dU h58
    ext k j
    rw [hcomm X k j, Matrix.smul_apply, smul_eq_mul, ← h58 k j]
    push_cast
    field_simp [hmc]
    ring
  exact ⟨hliouv, hcomm, heq60⟩

/-- **Confirmed Erratum `e001` (Sec. 5, Eq. 60, p. 13)**:
Eq. (60) prints `(ℏ² / m) [H, [H, x]] = ∂U/∂x` with `ℏ² / m` on the wrong side of the
equation (the true operator identity following from Eq. 58 `m(ω_j - ω_k)² ⟨k|x|j⟩ = ⟨k|∂U/∂x|j⟩`
and `H|j⟩ = ℏ ω_j |j⟩` is `[H, [H, x]] = (ℏ² / m) ∂U/∂x`).
At `s = 2, ℏ = 1, m = 2, ω = ![0, 1], X = !![0, 1; 1, 0], dU = !![0, 2; 2, 0]`,
Eq. (58) holds and `[H, [H, X]] = (1/2) • dU`, whereas `(1/2) • [H, [H, X]] ≠ dU`
(`1/2 ≠ 2` on the `(0, 1)` entry). -/
public theorem erratum_e001_eq60_hbar_sq_div_m_side :
    let H := diagHamiltonian 1 ![0, 1]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let dU : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 2, 0]
    let comm2 := H * (H * X - X * H) - (H * X - X * H) * H
    (∀ k j : Fin 2, (((2 * ((![0, 1] : Fin 2 → ℝ) j - (![0, 1] : Fin 2 → ℝ) k) ^ 2 : ℝ) : ℂ)) * X k j = dU k j) ∧
    comm2 = ((1 ^ 2 / 2 : ℝ) : ℂ) • dU ∧
    ((1 ^ 2 / 2 : ℝ) : ℂ) • comm2 ≠ dU := by
  intro H X dU comm2
  have h58 : ∀ k j : Fin 2,
      (((2 * ((![0, 1] : Fin 2 → ℝ) j - (![0, 1] : Fin 2 → ℝ) k) ^ 2 : ℝ) : ℂ)) * X k j = dU k j := by
    intro k j
    fin_cases k <;> fin_cases j <;> simp [X, dU]
  have hrep := (root_liouville_and_double_commutator_eq58_eq63 (L := 1) (hbar := 1) (m := 2)
    (by norm_num) (by norm_num) (fun _ _ => 0) ![0, 1]).2.2 X dU h58
  refine ⟨h58, hrep, fun hbad => ?_⟩
  have h01 := congrFun (congrFun hbad 0) 1
  change (((1 ^ 2 / 2 : ℝ) : ℂ) • (H * (H * X - X * H) - (H * X - X * H) * H)) 0 1 = dU 0 1 at h01
  rw [hrep] at h01
  simp [dU] at h01
  norm_num at h01

end QatlibQuantumMeasurement.Papers.RootInv03
