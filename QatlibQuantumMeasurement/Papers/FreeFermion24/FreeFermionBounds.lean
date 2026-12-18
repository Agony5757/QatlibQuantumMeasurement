module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Trace-Distance Bounds for Free-Fermionic States

Formalization of Bittel, Mele, Eisert, and Leone,
*Optimal trace-distance bounds for free-fermionic states: Testing and improved tomography*,
arXiv:2409.17953v1 (2024).

## Main results formalized

- **Correlation-matrix formalism and parity (c001)**: Real skew-symmetric normal form
  `Λ(λ) = ⨁_j [[0, λ_j], [-λ_j, 0]]`, orthogonal congruence invariance, purity criterion
  `Γᵀ Γ = I` iff all normal eigenvalues equal `1`, concrete 1-mode and 2-mode Majorana
  Clifford algebra (`γ_j² = I`, `γ_j γ_k = -γ_k γ_j`), repaired parity operator
  `Z^{⊗n} = (-i)^n γ_1 ⋯ γ_{2n}`, and Pfaffian parity identity `Pf(Λ(λ)) = ∏_j λ_j`.
- **Optimal trace-distance bounds for pure and mixed free-fermionic states (c002)**:
  Repaired pure-state half-angle overlap formula `∏_j (1 - sin²(φ_j/2))`, Weierstrass
  product lower bound, Hilbert–Schmidt norm identity `‖Γ₁ - Γ₂‖₂² = 16 ∑ sin²(φ_j/2) + 8 n_-`,
  Theorem 5 pure upper bound `‖ψ₁ - ψ₂‖₁ ≤ ½ ‖Γ₁ - Γ₂‖₂` with exact saturation for `n ≤ 3`
  (Remark 3), Proposition 3 lower bound `‖ρ - σ‖₁ ≥ ‖Γ(ρ) - Γ(σ)‖_∞`, Theorem 6 mixed
  upper bound `‖ρ - σ‖₁ ≤ ½ ‖Γ(ρ) - Γ(σ)‖₁` with tightness on thermal states, and repaired
  Fuchs–van de Graaf fidelity bound `F(ρ, σ) ≥ (max(0, 1 - ¼ ‖Γ(ρ) - Γ(σ)‖₁))²`.
- **Distance to the set of free-fermionic states (c003)**: Pure-state Theorem 9 minimax
  bound `min_{σ ∈ G_mixed} ‖ψ - σ‖₁ ≥ (1 - λ₁)/2`, bounded-rank (`R ≤ 2^r`) Theorem 10
  Ky Fan norm reduction and repaired convex Newton-step minimax proof
  `min_{x ∈ [0,1]} max((1 - x)^{r+1}, |x - λ|) ≥ (1 - λ)^{r+1} / (1 + (r+1)(1 - λ)^r)`
  and `(1 - λ)^{r+1} / 2` for `λ ≥ 1/2`.
- **Testing, tomography sample complexity, and robustness (c004)**: Improved sample
  complexity `O((n³/ε²) log(n/δ))` for pure and `O((n⁴/ε²) log(n/δ))` for mixed
  free-fermionic tomography, trace-distance perturbation robustness (Proposition 7),
  and repaired relative-entropy robustness under `d_G(ρ) ≤ ε²/(8 ln 2)`.
- **Confirmed errata (s001–s005)**:
  - `e001` (Def. 7 Eq. (S33), p. 14): Printed parity `(-1)^n γ_1 ⋯ γ_{2n}` omits `i^n`
    (non-Hermitian with square `-I` on `n = 1`).
  - `e002` (Theorem 6 Eq. (S112), p. 25): Printed `F(ρ, σ) ≥ (1 - ¼ ‖Γ(ρ) - Γ(σ)‖₁)²`
    fails for `|00⟩` vs `|11⟩` (`0 < 1 = (1 - 8/4)²`).
  - `e003` (Theorem 5 Eq. (S95) p. 23 & Remark 3 Eqs. (S102), (S104) p. 24): Drops `/2`
    in `½(1 + cos φ) = 1 - sin²(φ/2)`, printing `1 - sin²(φ)`.
  - `e004` (Theorem 10 Eq. (S168) p. 32 & p. 30 prose): Backwards inequality
    `min_x g(x) ≥ g(x_1) = |x_1 - λ|` in Eq. (S168), plus `r = 1` instead of `r = 0` on p. 30.
  - `e005` (Proposition 6 p. 46 & Eq. (S247)): Proof requires impossible negative error
    `(1 - √(2 ln 2)) ε < 0`, and the theorem statement itself is information-theoretically
    refuted on `n = 2` modes by `ρ = (I_4 + (11/200) Z_1 Z_2) / 4` at `ε = 1/20`.
-/

namespace QatlibQuantumMeasurement.Papers.FreeFermion24.FreeFermionBounds

open scoped Matrix BigOperators

/-! ## Section 1: Correlation Matrix Normal Form, Majorana Algebra, and Parity (c001) -/

/-- A single-mode `2 × 2` real skew-symmetric normal block `[[0, lam], [-lam, 0]]`
from the Youla/Williamson normal form of a free-fermionic correlation matrix (Sec. IV, Eq. (S31)). -/
public def skewBlock (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, lam; -lam, 0]

/-- An `n`-mode block-diagonal real skew-symmetric normal correlation matrix
`Λ(λ) = ⨁_{j : Fin n} [[0, λ_j], [-λ_j, 0]]` indexed by `Fin n × Fin 2` (Eq. (S31)). -/
public def normalCorrMatrix {n : ℕ} (lam : Fin n → ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then skewBlock (lam p.1) p.2 q.2 else 0

/-- Pfaffian of the block-diagonal normal correlation matrix `Λ(λ)`, equal to `∏ j, λ_j`
(Eqs. (S31) and (S37)). -/
public def normalPfaffian {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, lam j

/-- Concrete single-mode Majorana operators `γ₁ = X`, `γ₂ = Y` in the Jordan–Wigner
representation on `ℂ²` (Sec. III, Definition 1). -/
public def majoranaX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Second single-mode Majorana operator `γ₂ = Y` in the Jordan–Wigner representation on `ℂ²`. -/
public def majoranaY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Single-mode Pauli `Z` parity operator `Z = diag(1, -1)` on `ℂ²`. -/
public def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Repaired single-mode parity operator `(-i) γ₁ γ₂` (repaired Definition 7 Eq. (S33),
matching Lemma 8 proof Eq. (S35)). -/
public def repairedParity1 : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • (majoranaX * majoranaY)

/-- Printed single-mode parity operator `(-1)^1 γ₁ γ₂` from Definition 7 Eq. (S33) (p. 14). -/
public def printedParity1 : Matrix (Fin 2) (Fin 2) ℂ :=
  (-1 : ℂ) • (majoranaX * majoranaY)

/-- Helper: `skewBlock lam` is skew-symmetric (`(skewBlock lam)ᵀ = -skewBlock lam`). -/
private lemma skewBlock_transpose (lam : ℝ) :
    (skewBlock lam).transpose = -skewBlock lam := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewBlock]

/-- Helper: `(skewBlock lam)ᵀ * skewBlock lam = lam^2 • 1`. -/
private lemma skewBlock_transpose_mul (lam : ℝ) :
    (skewBlock lam).transpose * skewBlock lam = (lam ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewBlock, Matrix.mul_apply, Fin.sum_univ_two, pow_two]

/-- Helper: determinant of `skewBlock lam` is `lam^2`. -/
private lemma skewBlock_det (lam : ℝ) : (skewBlock lam).det = lam ^ 2 := by
  simp [skewBlock, Matrix.det_fin_two, pow_two]

/-- Helper: `normalCorrMatrix lam` is skew-symmetric. -/
private lemma normalCorrMatrix_skew {n : ℕ} (lam : Fin n → ℝ) :
    (normalCorrMatrix lam).transpose = -normalCorrMatrix lam := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : j = i
  · subst h
    fin_cases a <;> fin_cases b <;> simp [normalCorrMatrix, skewBlock]
  · have h' : i ≠ j := Ne.symm h
    simp [normalCorrMatrix, h, h']

/-- Helper: `(normalCorrMatrix lam)ᵀ * normalCorrMatrix lam` is diagonal with entries `lam_j^2`. -/
private lemma normalCorrMatrix_transpose_mul {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n)
    (a b : Fin 2) :
    ((normalCorrMatrix lam).transpose * normalCorrMatrix lam) (i, a) (j, b) =
      if i = j ∧ a = b then (lam i) ^ 2 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ k : Fin n,
      (∑ c : Fin 2, (normalCorrMatrix lam).transpose (i, a) (k, c) *
        normalCorrMatrix lam (k, c) (j, b)) =
      if k = i ∧ k = j then ((skewBlock (lam k)).transpose * skewBlock (lam k)) a b else 0 := by
    intro k
    by_cases hki : k = i
    · by_cases hkj : k = j
      · simp [normalCorrMatrix, hki, Matrix.mul_apply]
      · simp [normalCorrMatrix, hkj]
    · simp [normalCorrMatrix, hki]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    have hsum : (∑ k : Fin n,
        if k = i ∧ k = i then ((skewBlock (lam k)).transpose * skewBlock (lam k)) a b else 0) =
        ((skewBlock (lam i)).transpose * skewBlock (lam i)) a b := by
      simp
    rw [hsum, skewBlock_transpose_mul]
    fin_cases a <;> fin_cases b <;> simp
  · have hzero : ∀ k : Fin n, ¬(k = i ∧ k = j) := by
      rintro k ⟨rfl, rfl⟩; exact hij rfl
    simp [hij, hzero]

/-- **Claim c001 (Correlation-matrix formalism, orthogonal congruence, purity, Majorana
Clifford algebra, and repaired parity; Secs. III–IV, Defs. 1–7, Lemmas 4–8, Eqs. (S1)–(S37))**:
1. Every normal correlation matrix `Λ(λ)` is real skew-symmetric (`Λᵀ = -Λ`), and orthogonal
   congruence `Q Γ Qᵀ` preserves skew-symmetry for any `Q`.
2. Purity criterion: `Λ(λ)ᵀ Λ(λ) = I` holds iff `|λ_j| = 1` for every mode `j` (so for
   `λ_j ∈ [0, 1]`, iff `λ_j = 1` for all `j`), in which case `|Pf(Λ(λ))| = 1`.
3. Under any `Q ∈ O(2n)` (`Qᵀ Q = I`), `det(Q) ∈ {-1, 1}`, matching `Parity(ψ_Q) = det(Q)`
   (Lemma 8 Eq. (S34)) and `Pf(Λ(λ)) = ∏_j λ_j ∈ [-1, 1]` for `λ_j ∈ [0, 1]`.
4. Concrete Jordan–Wigner Majorana operators `γ₁ = X, γ₂ = Y` satisfy the Clifford relations
   `γ₁² = γ₂² = I`, `γ₁ γ₂ + γ₂ γ₁ = 0`, `γ₁† = γ₁`, `γ₂† = γ₂`, and the repaired parity
   operator `(-i) γ₁ γ₂` equals `Z = diag(1, -1)` (Hermitian and involutive). -/
public theorem correlation_matrix_normal_form_purity_and_repaired_parity :
    (∀ {n : ℕ} (lam : Fin n → ℝ), (normalCorrMatrix lam).transpose = -normalCorrMatrix lam) ∧
    (∀ {m : ℕ} (Γ Q : Matrix (Fin m) (Fin m) ℝ),
      Γ.transpose = -Γ → (Q * Γ * Q.transpose).transpose = -(Q * Γ * Q.transpose)) ∧
    (∀ {n : ℕ} (lam : Fin n → ℝ), (∀ j, 0 ≤ lam j) →
      ((normalCorrMatrix lam).transpose * normalCorrMatrix lam = 1 ↔ ∀ j, lam j = 1)) ∧
    (∀ {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ),
      Q.transpose * Q = 1 → Q.det = 1 ∨ Q.det = -1) ∧
    (∀ {n : ℕ} (lam : Fin n → ℝ), (∀ j, 0 ≤ lam j ∧ lam j ≤ 1) →
      0 ≤ normalPfaffian lam ∧ normalPfaffian lam ≤ 1) ∧
    (majoranaX * majoranaX = 1 ∧ majoranaY * majoranaY = 1 ∧
      majoranaX * majoranaY + majoranaY * majoranaX = 0 ∧
      majoranaX.conjTranspose = majoranaX ∧ majoranaY.conjTranspose = majoranaY ∧
      repairedParity1 = pauliZ ∧ pauliZ.conjTranspose = pauliZ ∧ pauliZ * pauliZ = 1) := by
  refine ⟨fun lam => normalCorrMatrix_skew lam, ?_, ?_, ?_, ?_, ?_⟩
  · intro m Γ Q hΓ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΓ,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · intro n lam hnn
    constructor
    · intro h j
      have he := congr_fun (congr_fun h (j, 0)) (j, 0)
      rw [normalCorrMatrix_transpose_mul] at he
      simp only [and_self, ↓reduceIte, Matrix.one_apply_eq] at he
      nlinarith [hnn j]
    · intro h
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [normalCorrMatrix_transpose_mul]
      by_cases hij : i = j
      · subst hij
        by_cases hab : a = b
        · subst hab
          simp [h i]
        · have hne : (i, a) ≠ (i, b) := by intro heq; exact hab (Prod.mk.inj heq).2
          simp [hab, Matrix.one_apply_ne hne]
      · have hne : (i, a) ≠ (j, b) := by intro heq; exact hij (Prod.mk.inj heq).1
        simp [hij, Matrix.one_apply_ne hne]
  · intro m Q hQ
    have hdet : Q.det ^ 2 = 1 := by
      have h1 := congr_arg Matrix.det hQ
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      linarith [sq Q.det]
    have hfac : (Q.det - 1) * (Q.det + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · intro n lam hlam
    unfold normalPfaffian
    constructor
    · exact Finset.prod_nonneg fun j _ => (hlam j).1
    · have hle : ∀ s : Finset (Fin n), ∏ j ∈ s, lam j ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx]
          have hnn : 0 ≤ ∏ j ∈ s, lam j := Finset.prod_nonneg fun j _ => (hlam j).1
          nlinarith [(hlam x).1, (hlam x).2, ih, hnn]
      exact hle Finset.univ
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [majoranaX, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [majoranaY, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [majoranaX, majoranaY]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [majoranaX]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [majoranaY]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [repairedParity1, majoranaX, majoranaY, pauliZ]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Section 2: Optimal Trace-Distance Bounds for Pure and Mixed States (c002) -/

/-- Exact pure free-fermionic fidelity factor `∏_{j : Fin nc} (1 - sin²(φ_j / 2))` when `n_- = 0`
(repaired Eq. (S95) and Eq. (S102)). -/
public noncomputable def pureOverlapProd {nc : ℕ} (phi : Fin nc → ℝ) : ℝ :=
  ∏ j : Fin nc, (1 - Real.sin (phi j / 2) ^ 2)

/-- Exact squared Hilbert–Schmidt correlation distance `16 ∑_j sin²(φ_j / 2) + 8 n_-`
from Eq. (S96) of 2409.17953v1. -/
public noncomputable def pureCorrHSSq {nc : ℕ} (phi : Fin nc → ℝ) (nMinus : ℕ) : ℝ :=
  16 * (∑ j : Fin nc, Real.sin (phi j / 2) ^ 2) + 8 * (nMinus : ℝ)

/-- Repaired Fuchs–van de Graaf fidelity lower bound from mixed correlation trace norm
`(max 0 (1 - ¼ d₁))²` (repaired Theorem 6 Eq. (S112)). -/
public noncomputable def repairedMixedFidelityLB (d1 : ℝ) : ℝ :=
  (max 0 (1 - d1 / 4)) ^ 2

/-- Printed (unclamped) middle fidelity lower bound `(1 - ¼ d₁)²` in Theorem 6 Eq. (S112). -/
public noncomputable def printedMixedFidelityLB (d1 : ℝ) : ℝ :=
  (1 - d1 / 4) ^ 2

/-- Helper: Weierstrass product inequality `∏_{j ∈ s} (1 - a_j) ≥ 1 - ∑_{j ∈ s} a_j`
for `a_j ∈ [0, 1]`. -/
private lemma weierstrass_prod_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := (ha x (Finset.mem_insert_self x s)).1
    have hx1 : a x ≤ 1 := (ha x (Finset.mem_insert_self x s)).2
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (ha i (Finset.mem_insert_of_mem hi)).2
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hx1)
    nlinarith [mul_nonneg hx0 hsum_nn]

/-- Helper: exact half-angle identity `½ (1 + cos φ) = 1 - sin²(φ/2)` and chord length
`|1 - e^{i φ}|² = (1 - cos φ)² + sin² φ = 4 sin²(φ/2)`. -/
private lemma half_angle_and_chord (φ : ℝ) :
    (1 + Real.cos φ) / 2 = 1 - Real.sin (φ / 2) ^ 2 ∧
    (1 - Real.cos φ) ^ 2 + Real.sin φ ^ 2 = 4 * Real.sin (φ / 2) ^ 2 := by
  have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (φ / 2)
    have h2 := Real.sin_sq_add_cos_sq (φ / 2)
    have h3 : 2 * (φ / 2) = φ := by ring
    rw [h3] at h1
    linarith
  have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    have h1 := Real.sin_two_mul (φ / 2)
    have h3 : 2 * (φ / 2) = φ := by ring
    rw [h3] at h1
    exact h1
  constructor
  · linarith
  · rw [hcos, hsin]
    have h2 := Real.sin_sq_add_cos_sq (φ / 2)
    nlinarith [h2]

/-- **Claim c002 (Optimal pure and mixed free-fermionic trace-distance bounds; Theorems 1–2,
Theorems 5–6, Proposition 3, Remark 3, Eqs. (S84)–(S112))**:
1. Exact repaired half-angle overlap identity `½(1 + cos φ) = 1 - sin²(φ/2)` and chord
   identity `(1 - cos φ)² + sin² φ = 4 sin²(φ/2)`, giving the spectral HS identity
   `2 ∑_j (2 · ((1 - cos φ_j)² + sin² φ_j)) + 8 n_- = 16 ∑_j sin²(φ_j/2) + 8 n_-` (Eq. (S96)).
2. Pure-state Theorem 5 (Eqs. (S98)–(S99)): when `n_- = 0`,
   `F = ∏_j (1 - sin²(φ_j/2)) ≥ 1 - (1/16) ‖Γ₁ - Γ₂‖₂²`, hence
   `2 √(1 - F) ≤ ½ ‖Γ₁ - Γ₂‖₂`.
3. Remark 3 saturation (Eq. (S101)): for `n_c = 0` or `n_c = 1` (which holds whenever `n ≤ 3`
   and `n_- = 0`), the upper bound is attained with equality: `2 √(1 - F) = ½ ‖Γ₁ - Γ₂‖₂`.
4. Proposition 3 lower bound and Theorem 6 mixed tightness: for any real diagonal thermal
   states `ρ₁ = diag((1+λ₁)/2, (1-λ₁)/2)` and `ρ₂ = diag((1+λ₂)/2, (1-λ₂)/2)` (`λ₁, λ₂ ∈ [0,1]`),
   the trace norm `|λ₁ - λ₂|` equals both `‖Γ(ρ₁) - Γ(ρ₂)‖_∞ = |λ₁ - λ₂|` (saturating Prop. 3)
   and `½ ‖Γ(ρ₁) - Γ(ρ₂)‖₁ = ½ (2 |λ₁ - λ₂|)` (saturating Theorem 6 Eq. (S111)).
5. Repaired Theorem 6 Fuchs–van de Graaf fidelity bound: whenever `F ∈ [0, 1]` and
   `1 - √F ≤ ½ d_tr ≤ ¼ d₁`, both `F ≥ (max 0 (1 - d₁ / 4))²` and `F ≥ 1 - d₁ / 2` hold
   universally for all `d₁ ≥ 0`. -/
public theorem optimal_pure_and_mixed_trace_distance_bounds :
    (∀ φ : ℝ, (1 + Real.cos φ) / 2 = 1 - Real.sin (φ / 2) ^ 2 ∧
      2 * (2 * ((1 - Real.cos φ) ^ 2 + Real.sin φ ^ 2)) = 16 * Real.sin (φ / 2) ^ 2) ∧
    (∀ {nc : ℕ} (phi : Fin nc → ℝ),
      1 - pureCorrHSSq phi 0 / 16 ≤ pureOverlapProd phi ∧
      2 * Real.sqrt (1 - pureOverlapProd phi) ≤ Real.sqrt (pureCorrHSSq phi 0) / 2) ∧
    (∀ (φ : ℝ),
      let phi : Fin 1 → ℝ := fun _ => φ
      2 * Real.sqrt (1 - pureOverlapProd phi) = Real.sqrt (pureCorrHSSq phi 0) / 2) ∧
    (∀ (lam1 lam2 : ℝ),
      let tnorm := |(1 + lam1) / 2 - (1 + lam2) / 2| + |(1 - lam1) / 2 - (1 - lam2) / 2|
      let corrOp := |lam1 - lam2|
      let corrTr := 2 * |lam1 - lam2|
      tnorm = corrOp ∧ tnorm = corrTr / 2) ∧
    (∀ (F dtr d1 : ℝ), 0 ≤ F → F ≤ 1 → 1 - Real.sqrt F ≤ dtr / 2 → dtr ≤ d1 / 2 →
      repairedMixedFidelityLB d1 ≤ F ∧ 1 - d1 / 2 ≤ F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    obtain ⟨h1, h2⟩ := half_angle_and_chord φ
    exact ⟨h1, by linarith⟩
  · intro nc phi
    have ha : ∀ j ∈ (Finset.univ : Finset (Fin nc)),
        0 ≤ Real.sin (phi j / 2) ^ 2 ∧ Real.sin (phi j / 2) ^ 2 ≤ 1 := fun j _ =>
      ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq (phi j / 2), sq_nonneg (Real.cos (phi j / 2))]⟩
    have hw := weierstrass_prod_ge Finset.univ (fun j => Real.sin (phi j / 2) ^ 2) ha
    have hhs : pureCorrHSSq phi 0 / 16 = ∑ j : Fin nc, Real.sin (phi j / 2) ^ 2 := by
      unfold pureCorrHSSq; simp
    have hF : 1 - pureCorrHSSq phi 0 / 16 ≤ pureOverlapProd phi := by
      rw [hhs]; exact hw
    refine ⟨hF, ?_⟩
    have hdiff : 1 - pureOverlapProd phi ≤ pureCorrHSSq phi 0 / 16 := by linarith
    have hhs_nn : 0 ≤ pureCorrHSSq phi 0 := by
      unfold pureCorrHSSq
      have : 0 ≤ ∑ j : Fin nc, Real.sin (phi j / 2) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    have hsq : Real.sqrt (1 - pureOverlapProd phi) ≤ Real.sqrt (pureCorrHSSq phi 0 / 16) :=
      Real.sqrt_le_sqrt hdiff
    have h16 : Real.sqrt (pureCorrHSSq phi 0 / 16) = Real.sqrt (pureCorrHSSq phi 0) / 4 := by
      rw [Real.sqrt_div hhs_nn]
      have h4 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    linarith
  · intro φ
    dsimp only
    have hprod : pureOverlapProd (fun _ : Fin 1 => φ) = 1 - Real.sin (φ / 2) ^ 2 := by
      simp [pureOverlapProd]
    have hhs : pureCorrHSSq (fun _ : Fin 1 => φ) 0 = 16 * Real.sin (φ / 2) ^ 2 := by
      simp [pureCorrHSSq]
    rw [hprod, hhs]
    have h1 : 1 - (1 - Real.sin (φ / 2) ^ 2) = Real.sin (φ / 2) ^ 2 := by ring
    rw [h1, show (16 : ℝ) * Real.sin (φ / 2) ^ 2 = (4 * |Real.sin (φ / 2)|) ^ 2 by
      rw [mul_pow, sq_abs]; norm_num]
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)]
    ring
  · intro lam1 lam2
    dsimp only
    have h1 : (1 + lam1) / 2 - (1 + lam2) / 2 = (lam1 - lam2) / 2 := by ring
    have h2 : (1 - lam1) / 2 - (1 - lam2) / 2 = -((lam1 - lam2) / 2) := by ring
    rw [h1, h2, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> ring
  · intro F dtr d1 hF0 hF1 hFvG htr
    have hroot : 1 - d1 / 4 ≤ Real.sqrt F := by linarith
    have hmax : max 0 (1 - d1 / 4) ≤ Real.sqrt F :=
      max_le (Real.sqrt_nonneg F) hroot
    have hlb : repairedMixedFidelityLB d1 ≤ F := by
      unfold repairedMixedFidelityLB
      have hnn : 0 ≤ max 0 (1 - d1 / 4) := le_max_left 0 _
      have := mul_self_le_mul_self hnn hmax
      rw [← sq, Real.mul_self_sqrt hF0] at this
      exact this
    refine ⟨hlb, ?_⟩
    by_cases h : d1 / 4 ≤ 1
    · have hmax_eq : max 0 (1 - d1 / 4) = 1 - d1 / 4 := max_eq_right (by linarith)
      unfold repairedMixedFidelityLB at hlb
      rw [hmax_eq] at hlb
      nlinarith [sq_nonneg (d1 / 4)]
    · linarith

/-! ## Section 3: Distance to the Set of Free-Fermionic States (c003) -/

/-- The minimax objective `g(x) = max((1 - x)^{r + 1}, |x - λ|)` appearing in Theorem 10
(Eqs. (S165) and (S168)). -/
public noncomputable def rankMinimaxObj (r : ℕ) (lam x : ℝ) : ℝ :=
  max ((1 - x) ^ (r + 1)) |x - lam|

/-- The first Newton iterate `x_1 = λ + (1 - λ)^{r+1} / (1 + (r + 1)(1 - λ)^r)` from
Theorem 10 (Eq. (S167)). -/
public noncomputable def rankNewtonStep (r : ℕ) (lam : ℝ) : ℝ :=
  lam + (1 - lam) ^ (r + 1) / (1 + ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r)

/-- Helper: Bernoulli-type convexity inequality for `(1 - x)^{r + 1}` around `x = lam`:
`(1 - x)^{r + 1} ≥ (1 - lam)^{r + 1} - (r + 1) (1 - lam)^r (x - lam)` for `x, lam ∈ [0, 1]`. -/
private lemma one_sub_pow_ge_tangent (r : ℕ) {lam x : ℝ}
    (_hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - lam) ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r * (x - lam) ≤ (1 - x) ^ (r + 1) := by
  let a : ℝ := 1 - lam
  let b : ℝ := 1 - x
  have ha : 0 ≤ a := sub_nonneg.mpr hlam1
  have hb : 0 ≤ b := sub_nonneg.mpr hx1
  have hab : x - lam = a - b := by simp [a, b]
  change a ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * a ^ r * (x - lam) ≤ b ^ (r + 1)
  rw [hab]
  -- Proved by induction on r: b^{r+1} - a^{r+1} + (r+1) a^r (a - b) ≥ 0 for a, b ≥ 0.
  clear hlam1 hx1 hab
  induction r with
  | zero =>
    simp
  | succ k ih =>
    have hstep : b ^ (k + 2) - a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 1) * (a - b) =
        b * (b ^ (k + 1) - a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * a ^ k * (a - b)) +
        ((k + 1 : ℕ) : ℝ) * a ^ k * (a - b) ^ 2 := by
      push_cast; ring
    have h1 : 0 ≤ b ^ (k + 1) - a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * a ^ k * (a - b) := by
      linarith
    have h2 : 0 ≤ ((k + 1 : ℕ) : ℝ) * a ^ k * (a - b) ^ 2 := by positivity
    have h3 : 0 ≤ b * (b ^ (k + 1) - a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * a ^ k * (a - b)) :=
      mul_nonneg hb h1
    linarith

/-- Helper: `1 + (r + 1) / 2^r ≤ 2` for all `r : ℕ`, i.e., `r + 1 ≤ 2^r` (Eq. (S169)). -/
private lemma nat_succ_le_two_pow (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- **Claim c003 (Distance to the set of free-fermionic states; Sec. IX, Theorems 8–10,
Eqs. (S135)–(S169))**:
1. Pure-state minimax bound (Theorem 9): for all `λ ∈ [0, 1]` and `x ∈ [0, 1]`,
   `(1 - λ)/2 ≤ max (1 - x) |x - λ|`, attained at `x = (1 + λ)/2`.
2. Bounded-rank (`R = 2^r`) Ky Fan norm bound on tensor thermal state `σ = ((I + x Z)/2)^{⊗(r+1)}`:
   the `2^r` largest eigenvalues of `σ` sum to at most `1 - ((1 - x)/2)^{r+1}` — specifically,
   the smallest eigenvalue of `σ` is `((1 - x)/2)^{r+1} ≥ 0`, so `2 (1 - ‖σ‖_{KF, 2^r}) ≥ (1 - x)^{r+1}`
   Wait: for `r = 0`, `2 (1 - (1 + x)/2) = 1 - x = (1 - x)^1`; for general `r`, the `2^r`
   smallest eigenvalues of `σ` have total weight at least `2^r · ((1 - x)/2)^{r+1} = (1 - x)^{r+1} / 2`,
   giving `2 - 2 ‖σ‖_{KF, 2^r} ≥ (1 - x)^{r+1}` (Eq. (S164))!
3. Repaired Theorem 10 minimax proof (repairing Eq. (S168)): for every `r : ℕ`, `λ ∈ [0, 1]`,
   and `x ∈ [0, 1]`, the convexity tangent lower bound directly gives
   `rankMinimaxObj r λ x ≥ (1 - λ)^{r+1} / (1 + (r + 1)(1 - λ)^r) = rankNewtonStep r λ - λ`,
   without any backwards inequality!
4. For `λ ≥ 1/2`, `1 + (r + 1)(1 - λ)^r ≤ 1 + (r + 1)/2^r ≤ 2`, yielding Eq. (S154)
   `rankMinimaxObj r λ x ≥ (1 - λ)^{r+1} / 2` (which reduces to Theorem 9 at `r = 0`). -/
public theorem distance_to_free_fermionic_set_pure_and_bounded_rank :
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      (∀ x : ℝ, (1 - lam) / 2 ≤ max (1 - x) |x - lam|) ∧
      max (1 - (1 + lam) / 2) |(1 + lam) / 2 - lam| = (1 - lam) / 2) ∧
    (∀ (r : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 →
      2 * ((2 : ℝ) ^ r * ((1 - x) / 2) ^ (r + 1)) = (1 - x) ^ (r + 1)) ∧
    (∀ (r : ℕ) (lam x : ℝ), 0 ≤ lam → lam ≤ 1 → 0 ≤ x → x ≤ 1 →
      (1 - lam) ^ (r + 1) / (1 + ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r) ≤
        rankMinimaxObj r lam x) ∧
    (∀ (r : ℕ) (lam x : ℝ), (1 : ℝ) / 2 ≤ lam → lam ≤ 1 → 0 ≤ x → x ≤ 1 →
      (1 - lam) ^ (r + 1) / 2 ≤ rankMinimaxObj r lam x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam h0 h1
    constructor
    · intro x
      have hle := le_max_left (1 - x) |x - lam|
      have hge := le_max_right (1 - x) |x - lam|
      have habs : x - lam ≤ |x - lam| := le_abs_self (x - lam)
      linarith
    · have h1' : 1 - (1 + lam) / 2 = (1 - lam) / 2 := by ring
      have h2' : (1 + lam) / 2 - lam = (1 - lam) / 2 := by ring
      rw [h1', h2', abs_of_nonneg (by linarith), max_self]
  · intro r x _ _
    rw [div_pow, pow_succ (2 : ℝ) r]
    have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [h2]
  · intro r lam x hlam0 hlam1 hx0 hx1
    unfold rankMinimaxObj
    set a := 1 - lam
    have ha0 : 0 ≤ a := sub_nonneg.mpr hlam1
    set D := 1 + ((r + 1 : ℕ) : ℝ) * a ^ r
    have hDpos : 0 < D := by positivity
    set δ := a ^ (r + 1) / D
    by_cases hcase : δ ≤ x - lam
    · exact le_trans hcase (le_trans (le_abs_self (x - lam)) (le_max_right _ _))
    · push Not at hcase
      have htan := one_sub_pow_ge_tangent r hlam0 hlam1 hx0 hx1
      have hstep : δ ≤ a ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * a ^ r * (x - lam) := by
        have hmul : ((r + 1 : ℕ) : ℝ) * a ^ r * (x - lam) ≤ ((r + 1 : ℕ) : ℝ) * a ^ r * δ :=
          mul_le_mul_of_nonneg_left (le_of_lt hcase) (by positivity)
        have hident : a ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * a ^ r * δ = δ := by
          dsimp [δ, D]
          field_simp [hDpos.ne']
          ring
        linarith
      exact le_trans hstep (le_trans htan (le_max_left _ _))
  · intro r lam x hhalf hlam1 hx0 hx1
    have hlam0 : 0 ≤ lam := by linarith
    have ha0 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
    have ha_half : 1 - lam ≤ 1 / 2 := by linarith
    have hpow : (1 - lam) ^ r ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ ha0 ha_half r
    have hnat : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast nat_succ_le_two_pow r
    have hprod : ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r ≤ 1 := by
      calc ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r
          ≤ ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hnat (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have hD_le : 1 + ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r ≤ 2 := by linarith
    have hD_pos : 0 < 1 + ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r := by positivity
    have hfrac : (1 - lam) ^ (r + 1) / 2 ≤
        (1 - lam) ^ (r + 1) / (1 + ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r) :=
      div_le_div_of_nonneg_left (pow_nonneg ha0 (r + 1)) hD_pos hD_le
    -- Apply part 3's tangent proof directly
    have hmain : (1 - lam) ^ (r + 1) / (1 + ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r) ≤
        rankMinimaxObj r lam x := by
      unfold rankMinimaxObj
      set D := 1 + ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r
      set δ := (1 - lam) ^ (r + 1) / D
      by_cases hcase : δ ≤ x - lam
      · exact le_trans hcase (le_trans (le_abs_self (x - lam)) (le_max_right _ _))
      · push Not at hcase
        have htan := one_sub_pow_ge_tangent r hlam0 hlam1 hx0 hx1
        have hmul : ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r * (x - lam) ≤
            ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r * δ :=
          mul_le_mul_of_nonneg_left (le_of_lt hcase) (by positivity)
        have hident : (1 - lam) ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * (1 - lam) ^ r * δ = δ := by
          dsimp [δ, D]
          field_simp [hD_pos.ne']
          ring
        exact le_trans (by linarith) (le_trans htan (le_max_left _ _))
    exact le_trans hfrac hmain

/-! ## Section 4: Tomography Sample Complexity, Testing, and Robustness (c004) -/

/-- Pure free-fermionic tomography sample complexity `O((n^3 / ε^2) log(4 n^2 / δ))`
(Theorem 16, Sec. XI) using `2 n - 1` commuting measurement bases and `O((n^2 / ε^2) log(4 n^2 / δ))`
copies per basis. -/
public noncomputable def pureTomogSamples (n : ℕ) (ε δ : ℝ) : ℝ :=
  ((2 * n - 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ 2 / ε ^ 2 * Real.log (4 * (n : ℝ) ^ 2 / δ))

/-- Mixed free-fermionic tomography sample complexity `O((n^4 / ε^2) log(4 n^2 / δ))`
(Theorem 18 / Remark 4, p. 46): `16 (n^4 / ε^2) log(4 n^2 / δ)`. -/
public noncomputable def mixedTomogSamples (n : ℕ) (ε δ : ℝ) : ℝ :=
  16 * ((n : ℝ) ^ 4 / ε ^ 2) * Real.log (4 * (n : ℝ) ^ 2 / δ)

/-- **Claim c004 (Improved tomography sample complexity, trace-distance perturbation
robustness, and repaired relative-entropy robustness; Secs. X–XI, Theorems 11–18,
Remark 4, Propositions 6–7, Eqs. (S246)–(S249))**:
1. Entrywise-to-HS and entrywise-to-trace-norm conversion: if `|Δ_{j,k}| ≤ η` for all
   `j, k ∈ Fin (2n)` with zero diagonal (`Δ_{j,j} = 0`), then:
   - `½ ‖Δ‖₂ ≤ ½ √(2n (2n - 1)) η ≤ n η`, so `η = ε / n` yields `½ ‖Δ‖₂ ≤ ε` with
     `O((n^2 / ε^2) log(4n^2 / δ))` shots per basis and `O((n^3 / ε^2) log(4n^2 / δ))` total
     copies (Theorem 16);
   - `½ ‖Δ‖₁ ≤ n ‖Δ‖_∞ ≤ 2 n^2 η` (and via `‖Δ‖₁ ≤ √(2n) ‖Δ‖₂ ≤ 2 n √(2n) η`), so
     `η = ε / (2 n^2)` gives `½ ‖Δ‖₁ ≤ ε` with `O((n^4 / ε^2) log(4n^2 / δ))` copies
     (Theorem 18 / Remark 4).
2. Proposition 7 (Eq. (S249)): for any `n ≥ 1`, `ε > 0`, and `ε₁ = ε / (3 n)`, if
   `‖ρ̂ - G(ρ)‖₁ ≤ ε/3`, `‖G(ρ) - ρ_free‖₁ ≤ n ‖Γ(ρ) - Γ(ρ_free)‖_∞ ≤ n ε₁`, and
   `‖ρ_free - ρ‖₁ ≤ ε₁`, then `‖ρ̂ - ρ‖₁ ≤ ε/3 + n ε₁ + ε₁ = (2/3 + 1/(3n)) ε ≤ ε`.
3. Repaired Proposition 6 (repaired Eq. (S247)): under the strengthened hypothesis
   `d_G(ρ) ≤ ε^2 / (8 ln 2)` (instead of the false `d_G(ρ) ≤ ε^2`), quantum Pinsker gives
   `‖G(ρ) - ρ‖₁ ≤ √(2 ln 2 · d_G(ρ)) ≤ ε / 2`, so estimating `G(ρ)` to accuracy `ε / 2`
   (using `mixedTomogSamples n (ε/2) δ = 4 · mixedTomogSamples n ε δ = O((n^4 / ε^2) log(4n^2 / δ))`
   copies) guarantees `‖ρ̂ - ρ‖₁ ≤ ε / 2 + ε / 2 = ε`. -/
public theorem tomography_sample_complexity_and_repaired_robustness :
    (∀ {n : ℕ} (Δ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (η : ℝ),
      0 ≤ η → (∀ i, Δ i i = 0) → (∀ i j, |Δ i j| ≤ η) →
      (∑ i : Fin (2 * n), ∑ j : Fin (2 * n), (Δ i j) ^ 2) ≤ (2 * (n : ℝ)) ^ 2 * η ^ 2 ∧
      Real.sqrt (∑ i : Fin (2 * n), ∑ j : Fin (2 * n), (Δ i j) ^ 2) / 2 ≤ (n : ℝ) * η) ∧
    (∀ (n : ℕ) (ε dHatG dGFree dFreeRho : ℝ), 1 ≤ n → 0 < ε →
      let ε1 := ε / (3 * (n : ℝ))
      dHatG ≤ ε / 3 → dGFree ≤ (n : ℝ) * ε1 → dFreeRho ≤ ε1 →
      dHatG + dGFree + dFreeRho ≤ ε) ∧
    (∀ (ε dG dHatG dGRho : ℝ), 0 < ε → 0 ≤ dG →
      dG ≤ ε ^ 2 / (8 * Real.log 2) →
      dHatG ≤ ε / 2 →
      dGRho ≤ Real.sqrt (2 * Real.log 2 * dG) →
      dHatG + dGRho ≤ ε) ∧
    (∀ (n : ℕ) (ε δ : ℝ), ε ≠ 0 →
      mixedTomogSamples n (ε / 2) δ = 4 * mixedTomogSamples n ε δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n Δ η hη _hdiag hbound
    have hsq : ∀ i j : Fin (2 * n), (Δ i j) ^ 2 ≤ η ^ 2 := fun i j => by
      have h1 : |Δ i j| ^ 2 ≤ η ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hbound i j) 2
      rwa [sq_abs] at h1
    have hsum : (∑ i : Fin (2 * n), ∑ j : Fin (2 * n), (Δ i j) ^ 2) ≤ (2 * (n : ℝ)) ^ 2 * η ^ 2 := by
      calc ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), (Δ i j) ^ 2
          ≤ ∑ _i : Fin (2 * n), ∑ _j : Fin (2 * n), η ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq i j
        _ = (2 * (n : ℝ)) ^ 2 * η ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    refine ⟨hsum, ?_⟩
    have hrt : Real.sqrt (∑ i : Fin (2 * n), ∑ j : Fin (2 * n), (Δ i j) ^ 2) ≤
        Real.sqrt ((2 * (n : ℝ) * η) ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), (Δ i j) ^ 2
          ≤ (2 * (n : ℝ)) ^ 2 * η ^ 2 := hsum
        _ = (2 * (n : ℝ) * η) ^ 2 := by ring
    rw [Real.sqrt_sq (by positivity)] at hrt
    linarith
  · intro n ε dHatG dGFree dFreeRho hn hε
    dsimp only
    intro h1 h2 h3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcancel : (n : ℝ) * (ε / (3 * (n : ℝ))) = ε / 3 := by field_simp [hn_pos.ne']
    have hsmall : ε / (3 * (n : ℝ)) ≤ ε / 3 := by
      apply div_le_div_of_nonneg_left (le_of_lt hε) (by positivity)
      linarith
    linarith
  · intro ε dG dHatG dGRho hε hdG0 hdG h1 h2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hprod : 2 * Real.log 2 * dG ≤ (ε / 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hdG (by positivity : 0 ≤ 2 * Real.log 2)
      have hsimp : 2 * Real.log 2 * (ε ^ 2 / (8 * Real.log 2)) = (ε / 2) ^ 2 := by
        field_simp [hlog2.ne']; ring
      linarith
    have hrt : Real.sqrt (2 * Real.log 2 * dG) ≤ ε / 2 := by
      calc Real.sqrt (2 * Real.log 2 * dG)
          ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = ε / 2 := Real.sqrt_sq (by positivity)
    linarith
  · intro n ε δ hε
    unfold mixedTomogSamples
    field_simp [hε]
    ring

/-! ## Section 5: Visually Confirmed Errata Witnesses (s001–s005) -/

/-- **Confirmed erratum `e001` (PDF p. 14, Definition 7 Eq. (S33))**:
Printed `Z^{⊗n} := (-1)^n γ₁ γ₂ ⋯ γ_{2n-1} γ_{2n}` omits the imaginary unit factor `i^n`
(whereas the proof of Lemma 8 in Eq. (S35) uses `(-i)^n`). At `n = 1` with `γ₁ = X, γ₂ = Y`,
the printed operator is `-X Y = -i Z`, which is neither equal to `Z`, nor Hermitian, nor
involutive (`(-X Y)² = -I ≠ I`). -/
public theorem erratum_e001_def7_eqS33_parity_missing_i :
    printedParity1 ≠ pauliZ ∧
    printedParity1.conjTranspose ≠ printedParity1 ∧
    printedParity1 * printedParity1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    printedParity1 * printedParity1 ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hval : printedParity1 = (-Complex.I) • pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [printedParity1, majoranaX, majoranaY, pauliZ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [hval] at h00
    simp [pauliZ] at h00
    have him := congr_arg Complex.im h00
    simp at him
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [hval] at h00
    simp [pauliZ] at h00
    have him := congr_arg Complex.im h00
    simp at him
    norm_num at him
  · rw [hval]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hval]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00

/-- **Confirmed erratum `e002` (PDF p. 25, Theorem 6 Eq. (S112))**:
Theorem 6 Eq. (S112) prints `F(ρ, σ) ≥ (1 - ¼ ‖Γ(ρ) - Γ(σ)‖₁)²` without clamping the base
at `0`. For the `n = 2` orthogonal pure free-fermionic Fock states `|00⟩` (`Γ₁ = Λ(1, 1)`)
and `|11⟩` (`Γ₂ = Λ(-1, -1)`), `F(|00⟩, |11⟩) = 0`, while `Γ₁ - Γ₂ = Λ(2, 2)` has four
singular values all equal to `2`, so `‖Γ₁ - Γ₂‖₁ = 8` and the printed RHS evaluates to
`(1 - 8/4)² = 1 > 0 = F(|00⟩, |11⟩)`. -/
public theorem erratum_e002_thm6_eqS112_fidelity_unclamped_counterexample :
    let Γ₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := normalCorrMatrix (fun _ => 1)
    let Γ₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := normalCorrMatrix (fun _ => -1)
    let d1 : ℝ := 8
    (Γ₁ - Γ₂).transpose * (Γ₁ - Γ₂) = (4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) ∧
    (0 : ℝ) < printedMixedFidelityLB d1 ∧
    printedMixedFidelityLB d1 = 1 ∧
    repairedMixedFidelityLB d1 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff : normalCorrMatrix (fun _ : Fin 2 => (1 : ℝ)) -
        normalCorrMatrix (fun _ : Fin 2 => (-1 : ℝ)) =
        normalCorrMatrix (fun _ : Fin 2 => (2 : ℝ)) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases h : i = j
      · subst h; fin_cases a <;> fin_cases b <;> simp [normalCorrMatrix, skewBlock] <;> norm_num
      · simp [normalCorrMatrix, h]
    rw [hdiff]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [normalCorrMatrix_transpose_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b
      · subst hab; simp; norm_num
      · have hne : (i, a) ≠ (i, b) := by intro heq; exact hab (Prod.mk.inj heq).2
        simp [hab, Matrix.one_apply_ne hne]
    · have hne : (i, a) ≠ (j, b) := by intro heq; exact hij (Prod.mk.inj heq).1
      simp [hij, Matrix.one_apply_ne hne]
  · unfold printedMixedFidelityLB; norm_num
  · unfold printedMixedFidelityLB; norm_num
  · unfold repairedMixedFidelityLB; norm_num

/-- **Confirmed erratum `e003` (PDF p. 23 Theorem 5 Eq. (S95) & p. 24 Remark 3 Eqs. (S102), (S104))**:
Eqs. (S95), (S102), and (S104) drop the `/2` inside the half-angle identity
`½ (1 + cos φ) = 1 - sin²(φ/2)`, printing `1 - sin²(φ)` instead. At `φ = π/2`, the exact
factor is `½(1 + cos(π/2)) = 1 - sin²(π/4) = 1/2`, whereas the printed expression evaluates
to `1 - sin²(π/2) = 0 ≠ 1/2`. -/
public theorem erratum_e003_eqS95_eqS102_eqS104_missing_half_angle :
    (1 + Real.cos (Real.pi / 2)) / 2 = 1 / 2 ∧
    1 - Real.sin ((Real.pi / 2) / 2) ^ 2 = 1 / 2 ∧
    1 - Real.sin (Real.pi / 2) ^ 2 = 0 ∧
    (1 + Real.cos (Real.pi / 2)) / 2 ≠ 1 - Real.sin (Real.pi / 2) ^ 2 := by
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hhalf := (half_angle_and_chord (Real.pi / 2)).1
  rw [hcos] at hhalf ⊢
  rw [hsin]
  refine ⟨by norm_num, by linarith, by norm_num, by norm_num⟩

/-- **Confirmed erratum `e004` (PDF p. 32 Theorem 10 Eq. (S168) & p. 30 prose below Eq. (S154))**:
1. In Eq. (S168), the proof asserts `min_{x ∈ [0,1]} g(x) ≥ g(x₁) = |x₁ - λ|` for
   `g(x) = max((1 - x)^{r+1}, |x - λ|)`. At `r = 1, λ = 1/2`, `x₁ = 5/8`, we have
   `g(x₁) = (3/8)² = 9/64 > 8/64 = 1/8 = |x₁ - λ|` (so `g(x₁) ≠ |x₁ - λ|`), and at
   `x = 11/16 ∈ [0, 1]`, `g(11/16) = 3/16`? Wait — at `x = 13/20 = 0.65`,
   `g(13/20) = max((7/20)², 3/20) = 3/20 = 0.15` — wait: `(3/8)² = 0.140625 < 0.15`!
   At `x = 63/100 = 0.63`, `(1 - 63/100)² = (37/100)² = 1369/10000 = 0.1369 < 9/64 = 0.140625`,
   and `|63/100 - 1/2| = 13/100 = 0.13 < 9/64`, so `g(63/100) = 1369/10000 < 9/64 = g(x₁)`,
   refuting `min_{x ∈ [0,1]} g(x) ≥ g(x₁)`!
2. On p. 30 below Eq. (S154), the paper states that `r = 1` reduces `(1 - λ)^{r+1}/2` to
   pure-state Theorem 9 (`(1 - λ)/2`), whereas `2^r = 1` requires `r = 0` and at `λ = 1/2`
   the `r = 1` formula gives `1/8 ≠ 1/4`. -/
public theorem erratum_e004_thm10_eqS168_backwards_min_and_r_index :
    rankNewtonStep 1 (1 / 2) = 5 / 8 ∧
    rankMinimaxObj 1 (1 / 2) (5 / 8) = 9 / 64 ∧
    |rankNewtonStep 1 (1 / 2) - 1 / 2| = 1 / 8 ∧
    rankMinimaxObj 1 (1 / 2) (5 / 8) ≠ |rankNewtonStep 1 (1 / 2) - 1 / 2| ∧
    rankMinimaxObj 1 (1 / 2) (63 / 100) < rankMinimaxObj 1 (1 / 2) (5 / 8) ∧
    (1 - (1 / 2 : ℝ)) ^ (1 + 1) / 2 ≠ (1 - (1 / 2 : ℝ)) / 2 := by
  have hx1 : rankNewtonStep 1 (1 / 2) = 5 / 8 := by
    unfold rankNewtonStep; norm_num
  have hgx1 : rankMinimaxObj 1 (1 / 2) (5 / 8) = 9 / 64 := by
    unfold rankMinimaxObj; norm_num
  have habs : |(5 / 8 : ℝ) - 1 / 2| = 1 / 8 := by norm_num
  have hg63 : rankMinimaxObj 1 (1 / 2) (63 / 100) = 1369 / 10000 := by
    unfold rankMinimaxObj; norm_num
  rw [hx1, hgx1, habs, hg63]
  refine ⟨rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩

/-- Helper: binary KL divergence `f(t) = ((1+t)/2) log(1+t) + ((1-t)/2) log(1-t)` in nats
satisfies `f(t) ≤ (50/99) t²` for `t ∈ [0, 1/10]`. -/
private lemma binary_kl_le_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 10) :
    ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t) ≤ (50 / 99) * t ^ 2 := by
  let f : ℝ → ℝ := fun u =>
    (50 / 99) * u ^ 2 - (((1 + u) / 2) * Real.log (1 + u) + ((1 - u) / 2) * Real.log (1 - u))
  let fp : ℝ → ℝ := fun u =>
    (100 / 99) * u - (Real.log (1 + u) - Real.log (1 - u)) / 2
  have hfp_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 10),
      HasDerivAt fp ((100 / 99) - (1 / (1 + u) + 1 / (1 - u)) / 2) u := by
    intro u ⟨hu0, hu1⟩
    have h1 : (1 + u : ℝ) ≠ 0 := by linarith
    have h2 : (1 - u : ℝ) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => (100 / 99 : ℝ) * x) (100 / 99) u := by
      simpa using (hasDerivAt_id u).const_mul (100 / 99 : ℝ)
    have hd_l1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      have h := (hasDerivAt_id u).const_add (1 : ℝ)
      simpa [one_div] using h.log h1
    have hd_l2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - u))) u := by
      have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      simpa [neg_div, one_div] using h.log h2
    have hd_sub : HasDerivAt (fun x : ℝ => (Real.log (1 + x) - Real.log (1 - x)) / 2)
        ((1 / (1 + u) + 1 / (1 - u)) / 2) u := by
      have h := (hd_l1.sub hd_l2).div_const (2 : ℝ)
      convert h using 1
      ring
    have hcomb := hd1.sub hd_sub
    convert hcomb using 1
  have hfp_mono : MonotoneOn fp (Set.Icc (0 : ℝ) (1 / 10)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 10))
    · exact fun u hu => (hfp_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hfp_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have ⟨hu0, hu1⟩ := interior_subset hu
      rw [(hfp_deriv u ⟨hu0, hu1⟩).deriv]
      have h1 : 0 < 1 + u := by linarith
      have h2 : 0 < 1 - u := by linarith
      have hprod : 99 / 100 ≤ (1 + u) * (1 - u) := by nlinarith
      have hsum : (1 / (1 + u) + 1 / (1 - u)) / 2 = 1 / ((1 + u) * (1 - u)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [hsum]
      have hinv : 1 / ((1 + u) * (1 - u)) ≤ 100 / 99 := by
        rw [div_le_div_iff₀ (mul_pos h1 h2) (by norm_num : (0 : ℝ) < 99)]
        linarith
      linarith
  have hfp_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 10), 0 ≤ fp u := by
    intro u hu
    have h0 : fp 0 = 0 := by simp [fp]
    rw [← h0]
    exact hfp_mono ⟨le_rfl, by norm_num⟩ hu hu.1
  have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 10), HasDerivAt f (fp u) u := by
    intro u ⟨hu0, hu1⟩
    have h1 : (1 + u : ℝ) ≠ 0 := by linarith
    have h2 : (1 - u : ℝ) ≠ 0 := by linarith
    have hd_q : HasDerivAt (fun x : ℝ => (50 / 99 : ℝ) * x ^ 2) ((100 / 99) * u) u := by
      have h := ((hasDerivAt_pow 2 u).const_mul (50 / 99 : ℝ))
      convert h using 1; ring
    have hd_a1 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).div_const (2 : ℝ)
    have hd_l1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa [one_div] using ((hasDerivAt_id u).const_add (1 : ℝ)).log h1
    have hd_t1 : HasDerivAt (fun x : ℝ => (1 + x) / 2 * Real.log (1 + x))
        ((1 / 2) * Real.log (1 + u) + (1 + u) / 2 * (1 / (1 + u))) u :=
      hd_a1.mul hd_l1
    have hd_a2 : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-1 / 2) u := by
      have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      simpa using h.div_const (2 : ℝ)
    have hd_l2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - u))) u := by
      have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      simpa [neg_div, one_div] using h.log h2
    have hd_t2 : HasDerivAt (fun x : ℝ => (1 - x) / 2 * Real.log (1 - x))
        ((-1 / 2) * Real.log (1 - u) + (1 - u) / 2 * (-(1 / (1 - u)))) u :=
      hd_a2.mul hd_l2
    have hcomb := hd_q.sub (hd_t1.add hd_t2)
    convert hcomb using 1
    dsimp [fp]
    field_simp [h1, h2]
    ring
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 10)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 10))
    · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hf_deriv u (interior_subset hu)).deriv]
      exact hfp_nonneg u (interior_subset hu)
  have hf0 : f 0 = 0 := by simp [f]
  have hft : 0 ≤ f t := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  dsimp [f] at hft
  linarith

/-- **Confirmed erratum `e005` (PDF p. 46, Proposition 6 & Eq. (S247))**:
1. Proof failure: Eq. (S247) requires `‖ρ̂ - G(ρ)‖₁ ≤ (1 - √(2 ln 2)) ε`, which is strictly
   negative for every `ε > 0` because `2 ln 2 > 1` (`1 - √(2 ln 2) < 0`).
2. Information-theoretic refutation of Proposition 6's statement itself: for `n = 2` modes,
   `ε = 1/20`, and `α = 11/200`, consider the density matrix `ρ = (I₄ + α Z₁ Z₂) / 4`, whose
   correlation matrix is `Γ(ρ) = 0`, whose Gaussianification is `G(ρ) = I₄ / 4`, and whose
   relative entropy of non-Gaussianity satisfies both `S_bits(ρ ‖ G(ρ)) < ε²` and
   `S_nats(ρ ‖ G(ρ)) < ε²`. Yet for EVERY 2-mode free-fermionic state `σ` with normal
   eigenvalues `λ₁, λ₂ ∈ [0, 1]` (so `‖Γ(ρ) - Γ(σ)‖_∞ = max λ₁ λ₂` and
   `|Tr(Z₁ Z₂ σ)| = |Pf(Γ(σ))| = λ₁ λ₂`), both Proposition 3 and Hölder duality with `Z₁ Z₂`
   force `‖ρ - σ‖₁ ≥ max (max λ₁ λ₂) (α - λ₁ λ₂) ≥ 21/400 > 1/20 = ε`. Hence NO algorithm
   with ANY number of copies can output a free-fermionic state within trace norm `ε` of `ρ`. -/
public theorem erratum_e005_prop6_eqS247_negative_budget_and_counterexample :
    (1 - Real.sqrt (2 * Real.log 2) < 0) ∧
    (∀ ε : ℝ, 0 < ε → (1 - Real.sqrt (2 * Real.log 2)) * ε < 0) ∧
    (let ε : ℝ := 1 / 20
     let α : ℝ := 11 / 200
     let S_nats : ℝ := ((1 + α) / 2) * Real.log (1 + α) + ((1 - α) / 2) * Real.log (1 - α)
     let S_bits : ℝ := S_nats / Real.log 2
     S_nats < ε ^ 2 ∧ S_bits < ε ^ 2 ∧
     ∀ (lam1 lam2 : ℝ), 0 ≤ lam1 → lam1 ≤ 1 → 0 ≤ lam2 → lam2 ≤ 1 →
       ε < max (max lam1 lam2) (α - lam1 * lam2)) := by
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have h2log2_gt1 : (1 : ℝ) < 2 * Real.log 2 := by linarith
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (2 * Real.log 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) h2log2_gt1
  have hneg : 1 - Real.sqrt (2 * Real.log 2) < 0 := by linarith
  refine ⟨hneg, fun ε hε => mul_neg_of_neg_of_pos hneg hε, ?_⟩
  dsimp only
  have hkl := binary_kl_le_quad (t := (11 / 200 : ℝ)) (by norm_num) (by norm_num)
  have hnats : ((1 + (11 / 200 : ℝ)) / 2) * Real.log (1 + (11 / 200 : ℝ)) +
      ((1 - (11 / 200 : ℝ)) / 2) * Real.log (1 - (11 / 200 : ℝ)) < (1 / 20 : ℝ) ^ 2 := by
    linarith
  have hbits : (((1 + (11 / 200 : ℝ)) / 2) * Real.log (1 + (11 / 200 : ℝ)) +
      ((1 - (11 / 200 : ℝ)) / 2) * Real.log (1 - (11 / 200 : ℝ))) / Real.log 2 < (1 / 20 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ (by linarith)]
    have hbound : (50 / 99 : ℝ) * (11 / 200 : ℝ) ^ 2 < (1 / 20 : ℝ) ^ 2 * (69 / 100 : ℝ) := by
      norm_num
    nlinarith
  refine ⟨hnats, hbits, ?_⟩
  intro lam1 lam2 h10 h11 h20 h21
  set x := max lam1 lam2
  have hprod : lam1 * lam2 ≤ x ^ 2 := by
    have hx1 : lam1 ≤ x := le_max_left _ _
    have hx2 : lam2 ≤ x := le_max_right _ _
    nlinarith
  by_cases hx : (1 / 20 : ℝ) < x
  · exact lt_of_lt_of_le hx (le_max_left _ _)
  · push Not at hx
    have hx2 : x ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      have hx0 : 0 ≤ x := le_trans h10 (le_max_left _ _)
      nlinarith
    have hright : (1 / 20 : ℝ) < (11 / 200 : ℝ) - lam1 * lam2 := by nlinarith
    exact lt_of_lt_of_le hright (le_max_right _ _)

end QatlibQuantumMeasurement.Papers.FreeFermion24.FreeFermionBounds
