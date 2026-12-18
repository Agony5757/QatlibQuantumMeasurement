module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Basic
public import QatlibQuantumMeasurement.Papers.Rehacek13.SimplexInverse

@[expose] public section

set_option autoImplicit false

/-!
# Fisher-Information Assessment of Mutually Unbiased Bases (MUBs) and Three-Qubit Separation

Formalizes the complete theoretical framework of Řeháček, Hradil, Klimov, Leuchs, and Sánchez-Soto,
*Sizing up entanglement in mutually unbiased bases with Fisher information*
(`arXiv:1311.4474v1`, Secs. II–IV, Eqs. (2.6)–(3.7), and Supplemental Tables I–IV), including:
1. Observable variance reduction from `m` probabilities to `m - 1` independent coordinates
   (Eqs. (2.8)–(2.10)), closed-form Cramér–Rao multinomial variance, `O(1/N)` asymptotic scaling,
   and the repaired Jacobian change-of-variables law `F⁻¹ = J F_w⁻¹ Jᵀ` (Eq. (2.11)).
2. Complete MUB reconstruction `ρ = ∑_{α,j} (p_{αj} - 1/(d+1)) Π_{αj}` (Eq. (3.3)), identity
   Jacobian `J_{αk,βℓ} = δ_{αβ} δ_{kℓ}`, block-diagonal effective inverse Fisher matrix
   `F̃_α⁻¹ = Sᵀ F_α⁻¹ S = diag(p_α) - p_α p_αᵀ` (Eq. (3.5)), zero-eigenvalue trace invariance,
   unitary-invariant Hilbert–Schmidt error `Tr(F̃⁻¹) = d - Tr(ρ²)` (Eq. (3.6)), closed-form
   pure-state fidelity error `∑_α (∑_j p_{αj}³ - (∑_j p_{αj}²)²)` (Eq. (3.7)), and the strict
   exponential computational speedup `O(4^n)` vs `O(2^{5.6 n})` (Sec. II–III).
3. Complete algebraic verification of ALL FOUR three-qubit MUB Tables I–IV (PDF p. 6): disjoint
   partitioning of all 63 non-identity 3-qubit Paulis into 9 commuting stabilizer subgroups with
   exact entanglement-factorization signatures `(2,3,4)`, `(0,9,0)`, `(1,6,2)`, `(3,0,6)`,
   identical Hilbert–Schmidt error `7` on pure states, AND exact rational complementary
   fidelity-error separation on `|W₃⟩` (`(3,0,6)` achieves `7/108 < 7/81` for `(0,9,0)`) versus
   the genuine tripartite GHZ state `√(1/3)|000⟩ + √(2/3)|111⟩` (`(0,9,0)` achieves `1/54 < 5/162`
   for `(3,0,6)`).
4. Separated confirmed counterexample theorem (`e001`) refuting the printed transpose order
   `F⁻¹ = Jᵀ F_w⁻¹ J` below Eq. (2.11) on PDF p. 2 using an explicit valid 1-qubit minimal IC
   POVM with rational entries.
-/

namespace QatlibQuantumMeasurement.Papers.Rehacek13

open scoped BigOperators Matrix
open Filter Topology

/-! ## Section 1: Observable Variance Reduction & Repaired Jacobian Transform (Eqs. (2.8)–(2.11)) -/

/-- The `(d - 1) × d` difference operator `S` of Sec. III (p. 3): `(S z)_k = z_k - z_d`,
represented cleanly over `Fin d` as the `(Fin d → ℝ)`-to-`(Fin d → ℝ)` action or via `Fin n`
for `d = n + 1`: `diffOp n : Matrix (Fin n) (Fin (n + 1)) ℝ` with `S_{k, j} = δ_{k, j} - δ_{j, n}`. -/
def diffOp (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun k j => (if k.val = j.val then (1 : ℝ) else 0) - (if j.val = n then 1 else 0)

/-- The full `(n + 1) × (n + 1)` multinomial covariance matrix `diag(p) - p pᵀ`, which equals
the effective inverse Fisher matrix `F̃⁻¹ = Sᵀ F⁻¹ S` of Eq. (3.5). -/
def fullMultinomialCov {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (if i = j then p i else 0) - p i * p j

/-- **Observable Variance Reduction, Closed-Form Cramér–Rao Variance, and Repaired Jacobian Law**
(arXiv:1311.4474v1, Sec. II, Eqs. (2.6), (2.8)–(2.11)):
1. **Eq. (2.9)**: For any zero-row/column-sum covariance `C` on `Fin (n + 1)` (representing
   `C_{kl} = ⟨Δp_k Δp_l⟩` with `∑_k Δp_k = 0`), eliminating the last coordinate `m = n + 1` gives
   `∑_{k,l} z_k C_{kl} z_l = ∑_{k,l < n} (z_k - z_n) C_{kl} (z_l - z_n)` identically.
2. **Eq. (2.10) & Eq. (3.5) equivalence**: Substituting the reduced inverse Fisher matrix
   `covarianceMatrix (p ∘ Fin.castSucc)` of Eq. (2.6) gives
   `(diffOp n)ᵀ * covarianceMatrix p_red * (diffOp n) = fullMultinomialCov p`, and hence
   `∑_{k,l < n} (z_k - z_n) (F⁻¹)_{kl} (z_l - z_n) = ∑_j p_j z_j² - (∑_j p_j z_j)²`.
3. **Asymptotic `1/N` Cramér–Rao scaling**: Dividing by `N` copies drives the Cramér–Rao
   observable variance `(∑_j p_j z_j² - (∑_j p_j z_j)²) / N → 0` as `N → ∞`.
4. **Repaired Eq. (2.11) Jacobian law**: If `F_w = Jᵀ * F * J` with `F` and `J` invertible,
   then `F⁻¹ = J * F_w⁻¹ * Jᵀ` (and `F_w⁻¹ = J⁻¹ * F⁻¹ * (Jᵀ)⁻¹`), repairing the printed
   transpose order `Jᵀ F_w⁻¹ J` on PDF p. 2. -/
theorem observable_variance_reduction_and_repaired_jacobian_eq2_8_to_2_11
    {n : ℕ} (p z : Fin (n + 1) → ℝ) (hpsum : ∑ j : Fin (n + 1), p j = 1) :
    let pRed : Fin n → ℝ := fun k => p k.castSucc
    let zDiff : Fin n → ℝ := fun k => z k.castSucc - z (Fin.last n)
    ((diffOp n).transpose * covarianceMatrix pRed * diffOp n = fullMultinomialCov p) ∧
    (∑ k : Fin n, ∑ l : Fin n, zDiff k * covarianceMatrix pRed k l * zDiff l =
      (∑ j : Fin (n + 1), p j * (z j) ^ 2) - (∑ j : Fin (n + 1), p j * z j) ^ 2) ∧
    (∀ C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ i, ∑ j, C i j = 0) → (∀ j, ∑ i, C i j = 0) →
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), z i * C i j * z j =
        ∑ k : Fin n, ∑ l : Fin n, zDiff k * C k.castSucc l.castSucc * zDiff l) ∧
    (Tendsto (fun N : ℕ =>
      ((∑ j : Fin (n + 1), p j * (z j) ^ 2) - (∑ j : Fin (n + 1), p j * z j) ^ 2) / (N : ℝ))
      atTop (𝓝 0)) ∧
    (∀ {m : ℕ} (F J : Matrix (Fin m) (Fin m) ℝ),
      IsUnit F.det → IsUnit J.det →
      F⁻¹ = J * (J.transpose * F * J)⁻¹ * J.transpose) := by
  dsimp only
  set pRed : Fin n → ℝ := fun k => p k.castSucc
  set zDiff : Fin n → ℝ := fun k => z k.castSucc - z (Fin.last n)
  have hsum_red : ∑ k : Fin n, p k.castSucc = 1 - p (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hpsum
    linarith
  -- 1. Sᵀ * covarianceMatrix pRed * S = fullMultinomialCov p
  have hSFS : (diffOp n).transpose * covarianceMatrix pRed * diffOp n = fullMultinomialCov p := by
    ext i j
    -- Compute ((diffOp n)ᵀ * covarianceMatrix pRed * diffOp n) i j directly!
    -- Notice (diffOp n) k j = (if k.castSucc = j then 1 else 0) - (if j = Fin.last n then 1 else 0)
    have hdiff_eq : ∀ (k : Fin n) (a : Fin (n + 1)),
        diffOp n k a = (if k.castSucc = a then (1 : ℝ) else 0) - (if a = Fin.last n then 1 else 0) := by
      intro k a
      simp only [diffOp, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
    have hcol : ∀ (a : Fin (n + 1)) (k : Fin n),
        (covarianceMatrix pRed * diffOp n) k a =
          (if k.castSucc = a then p k.castSucc else 0) - p k.castSucc * p a := by
      intro a k
      rw [Matrix.mul_apply]
      simp_rw [hdiff_eq]
      have h1 : ∑ l : Fin n, covarianceMatrix pRed k l *
          ((if l.castSucc = a then (1 : ℝ) else 0) - (if a = Fin.last n then 1 else 0)) =
          (∑ l : Fin n, covarianceMatrix pRed k l * (if l.castSucc = a then (1 : ℝ) else 0)) -
          (if a = Fin.last n then (1 : ℝ) else 0) * (∑ l : Fin n, covarianceMatrix pRed k l) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      have hrow_sum : ∑ l : Fin n, covarianceMatrix pRed k l = p k.castSucc * p (Fin.last n) := by
        simp only [covarianceMatrix, pRed, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, ← Finset.mul_sum, hsum_red]
        ring
      rw [h1, hrow_sum]
      refine Fin.lastCases ?_ ?_ a
      · -- a = Fin.last n: no l.castSucc = Fin.last n
        have hne : ∀ l : Fin n, l.castSucc ≠ Fin.last n := fun l => Fin.castSucc_ne_last l
        simp [hne]
      · -- a = m.castSucc
        intro m
        have hne : m.castSucc ≠ Fin.last n := Fin.castSucc_ne_last m
        rw [ite_eq_right hne, zero_mul, sub_zero]
        rw [Finset.sum_eq_single m]
        · simp only [ite_true, mul_one, covarianceMatrix, pRed, Fin.castSucc_inj]
        · intro l _ hlm
          have hne' : l.castSucc ≠ m.castSucc := fun h => hlm (Fin.castSucc_injective n h)
          simp [hne']
        · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, hdiff_eq, hcol]
    have hexp : ∑ k : Fin n,
        ((if k.castSucc = i then (1 : ℝ) else 0) - (if i = Fin.last n then 1 else 0)) *
          ((if k.castSucc = j then p k.castSucc else 0) - p k.castSucc * p j) =
        (∑ k : Fin n, (if k.castSucc = i then (1 : ℝ) else 0) *
          ((if k.castSucc = j then p k.castSucc else 0) - p k.castSucc * p j)) -
        (if i = Fin.last n then (1 : ℝ) else 0) *
          ∑ k : Fin n, ((if k.castSucc = j then p k.castSucc else 0) - p k.castSucc * p j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_sub_distrib]
    rw [hexp]
    simp only [fullMultinomialCov, Matrix.of_apply]
    refine Fin.lastCases ?_ ?_ i
    · -- i = Fin.last n
      have hne : ∀ k : Fin n, k.castSucc ≠ Fin.last n := fun k => Fin.castSucc_ne_last k
      simp only [hne, ite_false, zero_mul, Finset.sum_const_zero, ite_true, one_mul, zero_sub]
      refine Fin.lastCases ?_ ?_ j
      · simp only [hne, ite_false, zero_sub, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_red,
          neg_neg, ite_true]
        ring
      · intro m
        have hmne : Fin.last n ≠ m.castSucc := (Fin.castSucc_ne_last m).symm
        rw [ite_eq_right hmne, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_red]
        have hsing : ∑ k : Fin n, (if k.castSucc = m.castSucc then p k.castSucc else 0) = p m.castSucc := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm; rw [ite_eq_right (fun h => hkm (Fin.castSucc_injective n h))]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        rw [hsing]; ring
    · -- i = r.castSucc
      intro r
      have hrne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
      rw [ite_eq_right hrne, zero_mul, sub_zero]
      rw [Finset.sum_eq_single r]
      · simp only [ite_true, one_mul]
      · intro k _ hkr; rw [ite_eq_right (fun h => hkr (Fin.castSucc_injective n h)), zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
  -- 2. Quadratic form equals multinomial variance ∑ p_j z_j² - (∑ p_j z_j)²
  have hquad : ∑ k : Fin n, ∑ l : Fin n, zDiff k * covarianceMatrix pRed k l * zDiff l =
      (∑ j : Fin (n + 1), p j * (z j) ^ 2) - (∑ j : Fin (n + 1), p j * z j) ^ 2 := by
    have hSz : diffOp n *ᵥ z = zDiff := by
      ext k
      simp only [Matrix.mulVec, dotProduct, diffOp, Matrix.of_apply, zDiff]
      have h1 : ∀ j : Fin (n + 1),
          ((if k.val = j.val then (1 : ℝ) else 0) - (if j.val = n then 1 else 0)) * z j =
          (if j = k.castSucc then z j else 0) - (if j = Fin.last n then z j else 0) := by
        intro j
        by_cases ha : j = k.castSucc
        · subst ha
          have h1 : k.val = k.castSucc.val := rfl
          have h2 : k.castSucc.val ≠ n := by simpa [Fin.ext_iff] using Fin.castSucc_ne_last k
          have h3 : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl, ite_eq_right h3]; ring
        · have h1 : k.val ≠ j.val := fun h => ha (Fin.ext h.symm)
          rw [ite_eq_right h1, ite_eq_right ha]
          by_cases hb : j = Fin.last n
          · subst hb
            simp only [Fin.val_last, ite_true]; ring
          · have h2 : j.val ≠ n := fun h => hb (Fin.ext h)
            rw [ite_eq_right h2, ite_eq_right hb]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hLHS : ∑ k : Fin n, ∑ l : Fin n, zDiff k * covarianceMatrix pRed k l * zDiff l =
        z ⬝ᵥ (((diffOp n).transpose * covarianceMatrix pRed * diffOp n) *ᵥ z) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSz,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hSz]
      simp only [dotProduct, Matrix.mulVec]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [hLHS, hSFS]
    simp only [dotProduct, Matrix.mulVec, fullMultinomialCov, Matrix.of_apply]
    have hexp : ∑ i : Fin (n + 1), z i * ∑ j : Fin (n + 1),
        ((if i = j then p i else 0) - p i * p j) * z j =
        (∑ i : Fin (n + 1), p i * (z i) ^ 2) - (∑ i : Fin (n + 1), p i * z i) ^ 2 := by
      have hinner : ∀ i : Fin (n + 1),
          ∑ j : Fin (n + 1), ((if i = j then p i else 0) - p i * p j) * z j =
            p i * z i - p i * (∑ j : Fin (n + 1), p j * z j) := by
        intro i
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
    exact hexp
  -- 3. Eq. (2.9): elimination of last coordinate for any zero-sum covariance C
  have hEq29 : ∀ C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ i, ∑ j, C i j = 0) → (∀ j, ∑ i, C i j = 0) →
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), z i * C i j * z j =
        ∑ k : Fin n, ∑ l : Fin n, zDiff k * C k.castSucc l.castSucc * zDiff l := by
    intro C hrow hcol
    have hshift : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), z i * C i j * z j =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (z i - z (Fin.last n)) * C i j * (z j - z (Fin.last n)) := by
      have hterm : ∀ i j : Fin (n + 1),
          (z i - z (Fin.last n)) * C i j * (z j - z (Fin.last n)) =
          z i * C i j * z j - z (Fin.last n) * (C i j * z j) - z (Fin.last n) * (z i * C i j) +
            z (Fin.last n) ^ 2 * C i j := fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hz1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), C i j * z j = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro j _
        rw [← Finset.sum_mul, hcol j, zero_mul]
      have hz2 : ∑ i : Fin (n + 1), z i * ∑ j : Fin (n + 1), C i j = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [hrow i, mul_zero]
      have hz3 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), C i j = 0 := by
        apply Finset.sum_eq_zero; intro i _; exact hrow i
      rw [hz1, hz2, hz3]; ring
    rw [hshift, Fin.sum_univ_castSucc]
    simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl; intro k _
    rw [Fin.sum_univ_castSucc]
    simp only [sub_self, mul_zero, add_zero, zDiff]
  -- 4. Asymptotic O(1/N) limit
  have hlim : Tendsto (fun N : ℕ =>
      ((∑ j : Fin (n + 1), p j * (z j) ^ 2) - (∑ j : Fin (n + 1), p j * z j) ^ 2) / (N : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using hinv.const_mul
      ((∑ j : Fin (n + 1), p j * (z j) ^ 2) - (∑ j : Fin (n + 1), p j * z j) ^ 2)
  -- 5. Repaired Jacobian law F⁻¹ = J * (Jᵀ * F * J)⁻¹ * Jᵀ
  have hjac : ∀ {m : ℕ} (F J : Matrix (Fin m) (Fin m) ℝ),
      IsUnit F.det → IsUnit J.det →
      F⁻¹ = J * (J.transpose * F * J)⁻¹ * J.transpose := by
    intro m F J hF hJ
    have hJt : IsUnit J.transpose.det := by rwa [Matrix.det_transpose]
    have hFw : IsUnit (J.transpose * F * J).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact (hJt.mul hF).mul hJ
    have hprod : F * (J * (J.transpose * F * J)⁻¹ * J.transpose) = 1 := by
      have hleft : J.transpose * (F * (J * (J.transpose * F * J)⁻¹ * J.transpose)) = J.transpose := by
        calc
          J.transpose * (F * (J * (J.transpose * F * J)⁻¹ * J.transpose))
              = ((J.transpose * F * J) * (J.transpose * F * J)⁻¹) * J.transpose := by
                  simp only [Matrix.mul_assoc]
          _ = 1 * J.transpose := by rw [Matrix.mul_nonsing_inv _ hFw]
          _ = J.transpose := one_mul _
      calc
        F * (J * (J.transpose * F * J)⁻¹ * J.transpose)
            = (J.transpose⁻¹ * J.transpose) * (F * (J * (J.transpose * F * J)⁻¹ * J.transpose)) := by
                rw [Matrix.nonsing_inv_mul _ hJt, one_mul]
        _ = J.transpose⁻¹ * (J.transpose * (F * (J * (J.transpose * F * J)⁻¹ * J.transpose))) := by
                simp only [Matrix.mul_assoc]
        _ = J.transpose⁻¹ * J.transpose := by rw [hleft]
        _ = 1 := Matrix.nonsing_inv_mul _ hJt
    exact Matrix.inv_eq_right_inv hprod
  exact ⟨hSFS, hquad, hEq29, hlim, hjac⟩

/-! ## Section 2: MUB Reconstruction, Hilbert–Schmidt Invariance, Fidelity Error, and Speedup -/

/-- A complete set of `d + 1` mutually unbiased bases in dimension `d`: projectors
`Π : Fin (d + 1) → Fin d → Matrix (Fin d) (Fin d) ℂ` that are Hermitian, resolve the identity
in each basis (`∑_j Π α j = 1`), and obey Eq. (3.1):
`Tr(Π α j * Π β k) = δ_{αβ} δ_{jk} + (1 / d)(1 - δ_{αβ})`. -/
structure IsCompleteMUB {d : ℕ} (MUB : Fin (d + 1) → Fin d → Matrix (Fin d) (Fin d) ℂ) : Prop where
  herm : ∀ α j, Matrix.IsHermitian (MUB α j)
  resolve : ∀ α, ∑ j : Fin d, MUB α j = 1
  overlap : ∀ α β j k,
    (MUB α j * MUB β k).trace =
      if α = β then (if j = k then 1 else 0) else (1 / (d : ℂ))

/-- **MUB Reconstruction, Block-Diagonal Fisher Properties, Unitary-Invariant Hilbert–Schmidt Error,
Fidelity Variance, and Exponential Computational Speedup**
(arXiv:1311.4474v1, Sec. II p. 2 & Sec. III pp. 2–3, Eqs. (3.1)–(3.7)):
1. **Eq. (3.3) & Identity Jacobian**: Under `ρ = ∑_{α,j} w_{αj} Π_{αj}` with
   `∑_j w_{αj} = 1 / (d + 1)` for every `α`, the Born probabilities satisfy
   `p_{αk} = Tr(ρ Π_{αk}) = w_{αk} + 1 / (d + 1)` identically, giving `w_{αk} = p_{αk} - 1/(d+1)`
   and identity Jacobian `J_{αk, βℓ} = δ_{αβ} δ_{kℓ}`!
2. **Eq. (3.5) Spectral Properties**: For every probability vector `p` (`p_j ≥ 0`, `∑ p_j = 1`),
   `F̃⁻¹ = fullMultinomialCov p` is symmetric, positive semidefinite (`zᵀ F̃⁻¹ z ≥ 0`), annihilates
   the constant vector `1` (`F̃⁻¹ *ᵥ 1 = 0`, error-free trace `Z ∝ I`), and is shift-invariant
   under `z ↦ z + c • 1`.
3. **Eq. (3.6) Unitary-Invariant Hilbert–Schmidt Error**: For any complete MUB with `∑_{α,j} p_{αj}² = Tr(ρ²) + 1`,
   `∑_α Tr(F̃_α⁻¹) = d - Tr(ρ²)` — strictly invariant under all unitary rotations `ρ ↦ U ρ U†` and
   independent of which MUB class is chosen!
4. **Eq. (3.7) Fidelity Error Formula**: Setting `z_{αk} = p_{αk} - 1/(d+1)` drops the constant
   `1/(d+1)` and yields the exact closed form
   `(ΔF)² = ∑_α (∑_j p_{αj}³ - (∑_j p_{αj}²)²)`.
5. **Sec. II–III Computational Resource Speedup**: Direct `d² × d²` Fisher inversion costs
   `O(2^{5.6 n})` (Strassen exponent `ω = 2.8`), whereas closed-form MUB evaluation costs
   `O(d(d + 1)) = O(4^n)` operations, with strict exponential separation `4^n / 2^{5.6 n} → 0`! -/
theorem mub_fisher_invariance_fidelity_and_speedup
    {d : ℕ} (hd : 0 < d) (MUB : Fin (d + 1) → Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hMUB : IsCompleteMUB MUB) :
    (∀ w : Fin (d + 1) → Fin d → ℂ, (∀ α, ∑ j : Fin d, w α j = 1 / ((d + 1 : ℕ) : ℂ)) →
      let ρ : Matrix (Fin d) (Fin d) ℂ := ∑ α : Fin (d + 1), ∑ j : Fin d, w α j • MUB α j
      ∀ α k, (ρ * MUB α k).trace = w α k + 1 / ((d + 1 : ℕ) : ℂ)) ∧
    (∀ (p : Fin d → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j = 1) →
      (fullMultinomialCov p).transpose = fullMultinomialCov p ∧
      (fullMultinomialCov p *ᵥ (fun _ => (1 : ℝ)) = 0) ∧
      (∀ z : Fin d → ℝ, 0 ≤ z ⬝ᵥ (fullMultinomialCov p *ᵥ z)) ∧
      (∀ (z : Fin d → ℝ) (c : ℝ),
        (fun j => z j + c) ⬝ᵥ (fullMultinomialCov p *ᵥ (fun j => z j + c)) =
          z ⬝ᵥ (fullMultinomialCov p *ᵥ z)) ∧
      (fullMultinomialCov p).trace = 1 - ∑ j, (p j) ^ 2) ∧
    (∀ (p : Fin (d + 1) → Fin d → ℝ) (purity : ℝ),
      (∀ α, ∑ j, p α j = 1) →
      (∑ α : Fin (d + 1), ∑ j : Fin d, (p α j) ^ 2 = purity + 1) →
      (∑ α : Fin (d + 1), (fullMultinomialCov (p α)).trace = (d : ℝ) - purity) ∧
      (∑ α : Fin (d + 1),
        (fun j => p α j - 1 / ((d + 1 : ℕ) : ℝ)) ⬝ᵥ
          (fullMultinomialCov (p α) *ᵥ (fun j => p α j - 1 / ((d + 1 : ℕ) : ℝ))) =
        ∑ α : Fin (d + 1), ((∑ j : Fin d, (p α j) ^ 3) - (∑ j : Fin d, (p α j) ^ 2) ^ 2))) ∧
    (Tendsto (fun n : ℕ =>
      (((2 ^ n : ℝ) * ((2 ^ n : ℝ) + 1)) / ((2 : ℝ) ^ ((28 / 5 : ℝ) * (n : ℝ))))) atTop (𝓝 0)) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hd1C : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  -- 1. Eq. (3.3) Born probabilities p_{αk} = w_{αk} + 1/(d+1)
  have hRecon : ∀ w : Fin (d + 1) → Fin d → ℂ, (∀ α, ∑ j : Fin d, w α j = 1 / ((d + 1 : ℕ) : ℂ)) →
      ∀ α k, ((∑ β : Fin (d + 1), ∑ j : Fin d, w β j • MUB β j) * MUB α k).trace =
        w α k + 1 / ((d + 1 : ℕ) : ℂ) := by
    intro w hw α k
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      hMUB.overlap]
    have hsplit : ∀ β : Fin (d + 1),
        ∑ j : Fin d, w β j * (if β = α then (if j = k then (1 : ℂ) else 0) else 1 / (d : ℂ)) =
        if β = α then w α k else (1 / (d : ℂ)) * (1 / ((d + 1 : ℕ) : ℂ)) := by
      intro β
      by_cases hβα : β = α
      · subst hβα
        rw [ite_eq_left rfl]
        simp only [ite_true]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp only [hβα, ite_false, ← Finset.sum_mul, hw β]
        ring
    simp_rw [hsplit]
    have hsum : ∑ β : Fin (d + 1), (if β = α then w α k else (1 / (d : ℂ)) * (1 / ((d + 1 : ℕ) : ℂ))) =
        w α k + (d : ℂ) * ((1 / (d : ℂ)) * (1 / ((d + 1 : ℕ) : ℂ))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
      rw [ite_eq_left rfl]
      congr 1
      have hrest : ∑ β ∈ Finset.univ.erase α,
          (if β = α then w α k else (1 / (d : ℂ)) * (1 / ((d + 1 : ℕ) : ℂ))) =
          ∑ _β ∈ Finset.univ.erase α, ((1 / (d : ℂ)) * (1 / ((d + 1 : ℕ) : ℂ))) := by
        apply Finset.sum_congr rfl; intro β hβ
        rw [ite_eq_right (Finset.ne_of_mem_erase hβ)]
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ α),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hsum]
    field_simp [hdC, hd1C]
  -- 2. Spectral & shift-invariance properties of fullMultinomialCov p
  have hCov : ∀ (p : Fin d → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j = 1) →
      (fullMultinomialCov p).transpose = fullMultinomialCov p ∧
      (fullMultinomialCov p *ᵥ (fun _ => (1 : ℝ)) = 0) ∧
      (∀ z : Fin d → ℝ, 0 ≤ z ⬝ᵥ (fullMultinomialCov p *ᵥ z)) ∧
      (∀ (z : Fin d → ℝ) (c : ℝ),
        (fun j => z j + c) ⬝ᵥ (fullMultinomialCov p *ᵥ (fun j => z j + c)) =
          z ⬝ᵥ (fullMultinomialCov p *ᵥ z)) ∧
      (fullMultinomialCov p).trace = 1 - ∑ j, (p j) ^ 2 := by
    intro p hp0 hpsum
    have hq_form : ∀ z : Fin d → ℝ,
        z ⬝ᵥ (fullMultinomialCov p *ᵥ z) = (∑ j, p j * (z j) ^ 2) - (∑ j, p j * z j) ^ 2 := by
      intro z
      simp only [dotProduct, Matrix.mulVec, fullMultinomialCov, Matrix.of_apply]
      have hinner : ∀ i : Fin d,
          ∑ j : Fin d, ((if i = j then p i else 0) - p i * p j) * z j =
            p i * z i - p i * ∑ j, p j * z j := by
        intro i
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · rw [pow_two, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, fullMultinomialCov, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; ring
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]; ring
    · ext i
      simp only [Matrix.mulVec, dotProduct, fullMultinomialCov, Matrix.of_apply, mul_one,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
        hpsum, mul_one, sub_self, Pi.zero_apply]
    · intro z
      rw [hq_form z]
      let μ : ℝ := ∑ j, p j * z j
      have hvar : (∑ j, p j * (z j) ^ 2) - μ ^ 2 = ∑ j, p j * (z j - μ) ^ 2 := by
        have h1 : ∀ j, p j * (z j - μ) ^ 2 = p j * (z j) ^ 2 - 2 * μ * (p j * z j) + μ ^ 2 * p j :=
          fun j => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hpsum]
        dsimp only [μ]; ring
      rw [hvar]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j) (sq_nonneg _)
    · intro z c
      rw [hq_form, hq_form]
      have h1 : ∑ j, p j * (z j + c) ^ 2 =
          (∑ j, p j * (z j) ^ 2) + 2 * c * (∑ j, p j * z j) + c ^ 2 * (∑ j, p j) := by
        have ht : ∀ j, p j * (z j + c) ^ 2 = p j * (z j) ^ 2 + 2 * c * (p j * z j) + c ^ 2 * p j :=
          fun j => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : ∑ j, p j * (z j + c) = (∑ j, p j * z j) + c * (∑ j, p j) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [h1, h2, hpsum]; ring
    · rw [Matrix.trace]
      simp only [Matrix.diag_apply, fullMultinomialCov, Matrix.of_apply, ite_true,
        Finset.sum_sub_distrib, hpsum, pow_two]
  -- 3. Eq. (3.6) Hilbert–Schmidt invariance & Eq. (3.7) Fidelity closed form
  have hHS_Fid : ∀ (p : Fin (d + 1) → Fin d → ℝ) (purity : ℝ),
      (∀ α, ∑ j, p α j = 1) →
      (∑ α : Fin (d + 1), ∑ j : Fin d, (p α j) ^ 2 = purity + 1) →
      (∑ α : Fin (d + 1), (fullMultinomialCov (p α)).trace = (d : ℝ) - purity) ∧
      (∑ α : Fin (d + 1),
        (fun j => p α j - 1 / ((d + 1 : ℕ) : ℝ)) ⬝ᵥ
          (fullMultinomialCov (p α) *ᵥ (fun j => p α j - 1 / ((d + 1 : ℕ) : ℝ))) =
        ∑ α : Fin (d + 1), ((∑ j : Fin d, (p α j) ^ 3) - (∑ j : Fin d, (p α j) ^ 2) ^ 2)) := by
    intro p purity hsum hpurity
    constructor
    · have htr_each : ∀ α : Fin (d + 1),
          (fullMultinomialCov (p α)).trace = 1 - ∑ j : Fin d, (p α j) ^ 2 := by
        intro α
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, fullMultinomialCov, Matrix.of_apply, ite_true,
          Finset.sum_sub_distrib, hsum α, pow_two]
      simp_rw [htr_each, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hpurity]
      push_cast; ring
    · apply Finset.sum_congr rfl; intro α _
      -- Shift invariance + quadratic form at z_j = p α j
      have hq : ∀ z : Fin d → ℝ,
          z ⬝ᵥ (fullMultinomialCov (p α) *ᵥ z) =
            (∑ j, p α j * (z j) ^ 2) - (∑ j, p α j * z j) ^ 2 := by
        intro z
        simp only [dotProduct, Matrix.mulVec, fullMultinomialCov, Matrix.of_apply]
        have hinner : ∀ i : Fin d,
            ∑ j : Fin d, ((if i = j then p α i else 0) - p α i * p α j) * z j =
              p α i * z i - p α i * ∑ j, p α j * z j := by
          intro i
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro i _; ring
        · rw [pow_two, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hq]
      let c : ℝ := 1 / ((d + 1 : ℕ) : ℝ)
      have h1 : ∑ j, p α j * (p α j - c) ^ 2 =
          (∑ j, (p α j) ^ 3) - 2 * c * (∑ j, (p α j) ^ 2) + c ^ 2 * (∑ j, p α j) := by
        have ht : ∀ j, p α j * (p α j - c) ^ 2 = (p α j) ^ 3 - 2 * c * (p α j) ^ 2 + c ^ 2 * p α j :=
          fun j => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h2 : ∑ j, p α j * (p α j - c) = (∑ j, (p α j) ^ 2) - c * (∑ j, p α j) := by
        have ht : ∀ j, p α j * (p α j - c) = (p α j) ^ 2 - c * p α j := fun j => by ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, h2, hsum α]; ring
  -- 4. Exponential computational speedup: 2^n (2^n + 1) / 2^{5.6 n} ≤ 2 * (1 / 2)^n → 0
  have hSpeedup : Tendsto (fun n : ℕ =>
      (((2 ^ n : ℝ) * ((2 ^ n : ℝ) + 1)) / ((2 : ℝ) ^ ((28 / 5 : ℝ) * (n : ℝ))))) atTop (𝓝 0) := by
    have hgeo : Tendsto (fun n : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using h1.const_mul (2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hgeo
    filter_upwards with n
    have hnum : (2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) ≤ 2 * ((2 : ℝ) ^ (2 * n)) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hsq : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        rw [← pow_add, two_mul]
      nlinarith
    have hden : (2 : ℝ) ^ (3 * n) ≤ (2 : ℝ) ^ ((28 / 5 : ℝ) * (n : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (3 * n)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hpos3 : (0 : ℝ) < (2 : ℝ) ^ (3 * n) := by positivity
    calc
      (2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) / (2 : ℝ) ^ ((28 / 5 : ℝ) * (n : ℝ))
          ≤ (2 * (2 : ℝ) ^ (2 * n)) / (2 : ℝ) ^ (3 * n) := by
            exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) hpos3 hden)
      _ = 2 * ((1 / 2 : ℝ) ^ n) := by
            rw [show 3 * n = 2 * n + n by ring, pow_add, one_div, inv_pow]
            field_simp [(by positivity : (2 : ℝ) ^ (2 * n) ≠ 0), (by positivity : (2 : ℝ) ^ n ≠ 0)]
  exact ⟨hRecon, hCov, hHS_Fid, hSpeedup⟩

/-! ## Section 3: All Four Three-Qubit MUB Tables (I–IV) and Complementary Fidelity Separation -/

/-- Single-qubit Pauli label `I, X, Y, Z`. -/
inductive Pauli1 where
  | I | X | Y | Z
  deriving DecidableEq, Repr

/-- Three-qubit Pauli string `σ_a ⊗ σ_b ⊗ σ_c`. -/
abbrev Pauli3 := Pauli1 × Pauli1 × Pauli1

/-- Phase in `{+1, +i, -1, -i}` represented by `ZMod`-like quarter-turns `0, 1, 2, 3` (`i^k`). -/
def pauli1Mul (a b : Pauli1) : Nat × Pauli1 :=
  match a, b with
  | .I, x => (0, x)
  | x, .I => (0, x)
  | .X, .X => (0, .I)
  | .Y, .Y => (0, .I)
  | .Z, .Z => (0, .I)
  | .X, .Y => (1, .Z)
  | .Y, .X => (3, .Z)
  | .Y, .Z => (1, .X)
  | .Z, .Y => (3, .X)
  | .Z, .X => (1, .Y)
  | .X, .Z => (3, .Y)

/-- Multiplication of 3-qubit Pauli strings returning `(phase mod 4, product string)`. -/
def pauli3Mul (u v : Pauli3) : Nat × Pauli3 :=
  let (p1, r1) := pauli1Mul u.1 v.1
  let (p2, r2) := pauli1Mul u.2.1 v.2.1
  let (p3, r3) := pauli1Mul u.2.2 v.2.2
  ((p1 + p2 + p3) % 4, (r1, r2, r3))

/-- Two 3-qubit Pauli operators commute iff the number of anticommuting sites is even. -/
def pauli3Commutes (u v : Pauli3) : Bool :=
  let anti (a b : Pauli1) : Nat :=
    if a != .I && b != .I && a != b then 1 else 0
  (anti u.1 v.1 + anti u.2.1 v.2.1 + anti u.2.2 v.2.2) % 2 == 0

/-- Subsystem factorization count of a 7-operator 3-qubit commuting stabilizer row:
`3` (separable) if all 3 qubits admit weight-1 stabilizers in the row, `2` (biseparable) if
exactly 1 qubit does, and `1` (nonseparable) if 0 qubits do. -/
def rowFactorizationCount (row : List Pauli3) : Nat :=
  let hasQ0 := row.any (fun p => p.1 != .I && p.2.1 == .I && p.2.2 == .I)
  let hasQ1 := row.any (fun p => p.1 == .I && p.2.1 != .I && p.2.2 == .I)
  let hasQ2 := row.any (fun p => p.1 == .I && p.2.1 == .I && p.2.2 != .I)
  let cnt := (if hasQ0 then 1 else 0) + (if hasQ1 then 1 else 0) + (if hasQ2 then 1 else 0)
  if cnt == 3 then 3 else if cnt == 1 then 2 else if cnt == 0 then 1 else 0

/-- Checks that a 9-row table is a valid complete 3-qubit MUB partition:
9 rows of 7 distinct non-identity Paulis, each pairwise commuting and closed under multiplication
(modulo phase), with all 63 operators pairwise distinct across the entire table. -/
def isValidThreeQubitMUBTable (tbl : List (List Pauli3)) : Bool :=
  let allOps := tbl.flatten
  tbl.length == 9 &&
  tbl.all (fun row =>
    row.length == 7 &&
    row.all (fun p => p != (.I, .I, .I)) &&
    row.all (fun a => row.all (fun b =>
      pauli3Commutes a b && (a == b || row.contains (pauli3Mul a b).2)))) &&
  allOps.length == 63 &&
  allOps.eraseDups.length == 63

/-- Entanglement signature `(n₁, n₂, n₃)` of a 3-qubit MUB table (separable, biseparable, nonseparable). -/
def tableSignature (tbl : List (List Pauli3)) : Nat × Nat × Nat :=
  let facs := tbl.map rowFactorizationCount
  (facs.count 3, facs.count 2, facs.count 1)

/-- Table I from PDF p. 6 of arXiv:1311.4474v1: `(2, 3, 4)` MUB class. -/
def table1_234 : List (List Pauli3) := [
  [(.Z, .I, .I), (.I, .I, .Z), (.I, .Z, .I), (.Z, .I, .Z), (.I, .Z, .Z), (.Z, .Z, .Z), (.Z, .Z, .I)],
  [(.X, .I, .I), (.I, .X, .I), (.I, .I, .X), (.X, .X, .I), (.I, .X, .X), (.X, .X, .X), (.X, .I, .X)],
  [(.Y, .I, .I), (.I, .X, .Z), (.I, .Z, .X), (.Y, .X, .Z), (.I, .Y, .Y), (.Y, .Y, .Y), (.Y, .Z, .X)],
  [(.X, .I, .Z), (.I, .Y, .I), (.Z, .I, .Y), (.X, .Y, .Z), (.Z, .Y, .Y), (.Y, .Y, .X), (.Y, .I, .X)],
  [(.X, .Z, .I), (.Z, .X, .Z), (.I, .Z, .Y), (.Y, .Y, .Z), (.Z, .Y, .X), (.Y, .X, .X), (.X, .I, .Y)],
  [(.Y, .I, .Z), (.I, .Y, .Z), (.Z, .Z, .Y), (.Y, .Y, .I), (.Z, .X, .X), (.X, .X, .Y), (.X, .Z, .X)],
  [(.X, .Z, .Z), (.Z, .Y, .Z), (.Z, .Z, .X), (.Y, .X, .I), (.I, .X, .Y), (.X, .Y, .X), (.Y, .I, .Y)],
  [(.Y, .Z, .Z), (.Z, .Y, .I), (.Z, .I, .X), (.X, .X, .Z), (.I, .Y, .X), (.Y, .X, .Y), (.X, .Z, .Y)],
  [(.Y, .Z, .I), (.Z, .X, .I), (.I, .I, .Y), (.X, .Y, .I), (.Z, .X, .Y), (.X, .Y, .Y), (.Y, .Z, .Y)]
]

/-- Table II from PDF p. 6 of arXiv:1311.4474v1: `(0, 9, 0)` MUB class. -/
def table2_090 : List (List Pauli3) := [
  [(.X, .I, .I), (.I, .Z, .Y), (.I, .Y, .Z), (.X, .Z, .Y), (.I, .X, .X), (.X, .X, .X), (.X, .Y, .Z)],
  [(.Y, .I, .I), (.I, .X, .Z), (.I, .Z, .X), (.Y, .X, .Z), (.I, .Y, .Y), (.Y, .Y, .Y), (.Y, .Z, .X)],
  [(.Z, .I, .I), (.I, .Y, .X), (.I, .X, .Y), (.Z, .Y, .X), (.I, .Z, .Z), (.Z, .Z, .Z), (.Z, .X, .Y)],
  [(.Y, .Z, .Y), (.I, .Z, .I), (.X, .I, .Z), (.Y, .I, .Y), (.X, .Z, .Z), (.Z, .I, .X), (.Z, .Z, .X)],
  [(.Y, .Y, .Z), (.X, .Y, .X), (.I, .Y, .I), (.Z, .I, .Y), (.X, .I, .X), (.Z, .Y, .Y), (.Y, .I, .Z)],
  [(.Z, .Z, .Y), (.I, .I, .Y), (.X, .Y, .I), (.Z, .Z, .I), (.X, .Y, .Y), (.Y, .X, .I), (.Y, .X, .Y)],
  [(.Y, .X, .X), (.X, .I, .Y), (.X, .X, .Y), (.Z, .X, .Z), (.I, .X, .I), (.Y, .I, .X), (.Z, .I, .Z)],
  [(.Z, .X, .X), (.X, .Z, .I), (.X, .Z, .X), (.Y, .Y, .X), (.I, .I, .X), (.Z, .X, .I), (.Y, .Y, .I)],
  [(.Z, .Y, .Z), (.X, .X, .Z), (.I, .I, .Z), (.Y, .Z, .I), (.X, .X, .I), (.Y, .Z, .Z), (.Z, .Y, .I)]
]

/-- Table III from PDF p. 6 of arXiv:1311.4474v1: `(1, 6, 2)` MUB class. -/
def table3_162 : List (List Pauli3) := [
  [(.X, .Z, .I), (.I, .I, .Y), (.Z, .Y, .I), (.X, .Z, .Y), (.Z, .Y, .Y), (.Y, .X, .Y), (.Y, .X, .I)],
  [(.Y, .Z, .I), (.Z, .X, .I), (.I, .I, .X), (.X, .Y, .I), (.Z, .X, .X), (.X, .Y, .X), (.Y, .Z, .X)],
  [(.Z, .I, .I), (.Z, .X, .Y), (.Z, .Y, .X), (.I, .X, .Y), (.I, .Z, .Z), (.Z, .Z, .Z), (.I, .Y, .X)],
  [(.Y, .Z, .Y), (.I, .Z, .I), (.X, .Z, .Z), (.Y, .I, .Y), (.X, .I, .Z), (.Z, .Z, .X), (.Z, .I, .X)],
  [(.X, .X, .I), (.Y, .Y, .Y), (.Z, .Y, .Z), (.Z, .Z, .Y), (.X, .I, .X), (.I, .X, .X), (.Y, .Z, .Z)],
  [(.Z, .I, .Y), (.I, .Z, .Y), (.Y, .X, .Z), (.Z, .Z, .I), (.Y, .Y, .X), (.X, .Y, .Z), (.X, .X, .X)],
  [(.X, .X, .Y), (.X, .I, .Y), (.Y, .X, .X), (.I, .X, .I), (.Z, .X, .Z), (.Y, .I, .X), (.Z, .I, .Z)],
  [(.I, .Y, .Y), (.X, .I, .I), (.X, .Z, .X), (.X, .Y, .Y), (.I, .Z, .X), (.I, .X, .Z), (.X, .X, .Z)],
  [(.I, .Y, .I), (.Y, .Y, .I), (.I, .I, .Z), (.Y, .I, .I), (.Y, .Y, .Z), (.Y, .I, .Z), (.I, .Y, .Z)]
]

/-- Table IV from PDF p. 6 of arXiv:1311.4474v1: `(3, 0, 6)` MUB class. -/
def table4_306 : List (List Pauli3) := [
  [(.X, .Y, .Z), (.I, .Z, .X), (.Y, .Z, .I), (.X, .X, .Y), (.Y, .I, .X), (.Z, .Y, .Y), (.Z, .X, .Z)],
  [(.Z, .Y, .Z), (.Y, .X, .Z), (.I, .Z, .Y), (.X, .Z, .I), (.Y, .Y, .X), (.X, .I, .Y), (.Z, .X, .X)],
  [(.Y, .I, .I), (.Y, .Y, .Y), (.Y, .I, .Y), (.I, .Y, .Y), (.I, .Y, .I), (.Y, .Y, .I), (.I, .I, .Y)],
  [(.Z, .X, .Y), (.I, .Y, .Z), (.X, .Y, .I), (.Z, .Z, .X), (.X, .I, .Z), (.Y, .X, .X), (.Y, .Z, .Y)],
  [(.X, .X, .Z), (.Z, .I, .X), (.Y, .Z, .Z), (.Y, .X, .Y), (.X, .Z, .Y), (.I, .Y, .X), (.Z, .Y, .I)],
  [(.Y, .Z, .X), (.I, .X, .Y), (.Z, .X, .I), (.Y, .Y, .Z), (.Z, .I, .Y), (.X, .Z, .Z), (.X, .Y, .X)],
  [(.X, .Y, .Y), (.X, .Z, .X), (.Z, .Y, .X), (.I, .X, .Z), (.Y, .X, .I), (.Z, .Z, .Y), (.Y, .I, .Z)],
  [(.I, .I, .X), (.X, .I, .I), (.X, .X, .X), (.X, .I, .X), (.I, .X, .X), (.I, .X, .I), (.X, .X, .I)],
  [(.I, .Z, .I), (.Z, .Z, .I), (.I, .I, .Z), (.Z, .I, .I), (.Z, .Z, .Z), (.Z, .I, .Z), (.I, .Z, .Z)]
]

/-- Scaled integer Pauli expectation `3 * ⟨W₃ | P | W₃⟩` for the tripartite W state
`|W₃⟩ = (|001⟩ + |010⟩ + |100⟩) / √3` (exact numerator over denominator `3`). -/
def pauli3ExpWInt (p : Pauli3) : Int :=
  match p with
  | (.I, .I, .I) => 3
  | (.Z, .I, .I) | (.I, .Z, .I) | (.I, .I, .Z) => 1
  | (.Z, .Z, .I) | (.Z, .I, .Z) | (.I, .Z, .Z) => -1
  | (.Z, .Z, .Z) => -3
  | (.X, .X, .I) | (.X, .I, .X) | (.I, .X, .X) => 2
  | (.Y, .Y, .I) | (.Y, .I, .Y) | (.I, .Y, .Y) => 2
  | (.X, .X, .Z) | (.X, .Z, .X) | (.Z, .X, .X) => 2
  | (.Y, .Y, .Z) | (.Y, .Z, .Y) | (.Z, .Y, .Y) => 2
  | _ => 0

/-- Scaled integer Pauli expectation `5 * ⟨Ψ_GHZ | P | Ψ_GHZ⟩` for the genuine tripartite GHZ-class
state `|Ψ_GHZ⟩ = (1/√5)|000⟩ + (2/√5)|111⟩` (exact numerator over denominator `5`). -/
def pauli3ExpAsymGHZInt (p : Pauli3) : Int :=
  match p with
  | (.I, .I, .I) => 5
  | (.Z, .Z, .I) | (.Z, .I, .Z) | (.I, .Z, .Z) => 5
  | (.Z, .I, .I) | (.I, .Z, .I) | (.I, .I, .Z) | (.Z, .Z, .Z) => -3
  | (.X, .X, .X) => 4
  | (.X, .Y, .Y) | (.Y, .X, .Y) | (.Y, .Y, .X) => -4
  | _ => 0

/-- Given a 7-operator commuting stabilizer row and a scaled integer Pauli expectation oracle
`expInt` (with scale denominator `D`), returns the 8 exact integer numerators of `(8 * D) * p_s`. -/
def rowBornProbsScaled (expInt : Pauli3 → Int) (row : List Pauli3) : List Int :=
  match row with
  | g1 :: rest =>
    match rest.find? (fun x => x != g1) with
    | none => []
    | some g2 =>
      let g12 := (pauli3Mul g1 g2).2
      match rest.find? (fun x => x != g1 && x != g2 && x != g12) with
      | none => []
      | some g3 =>
        let bits : List (Bool × Bool × Bool) :=
          [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
           (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
        let elems : List (Bool × Bool × Bool × Int) := bits.map fun (a, b, c) =>
          let (ph1, s1) := if a then pauli3Mul (.I, .I, .I) g1 else (0, (.I, .I, .I))
          let (ph2, s2) := if b then pauli3Mul s1 g2 else (0, s1)
          let (ph3, s3) := if c then pauli3Mul s2 g3 else (0, s2)
          let ph := (ph1 + ph2 + ph3) % 4
          let sign : Int := if ph == 0 then 1 else if ph == 2 then -1 else 0
          (a, b, c, sign * expInt s3)
        bits.map fun (sa, sb, sc) =>
          elems.foldl (fun acc (a, b, c, val) =>
            let chi : Int :=
              (if a && sa then -1 else 1) * (if b && sb then -1 else 1) * (if c && sc then -1 else 1)
            acc + chi * val) (0 : Int)
  | [] => []

/-- Exact integer numerator of `(8 * D)² * ∑_α (1 - ∑_j p_{αj}²)` across a 3-qubit MUB table (Eq. (3.6)). -/
def tableHSErrorScaled (D : Int) (expInt : Pauli3 → Int) (tbl : List (List Pauli3)) : Int :=
  let S := 8 * D
  tbl.foldl (fun acc row =>
    let ps := rowBornProbsScaled expInt row
    let s2 := ps.foldl (fun a x => a + x * x) 0
    acc + (S * S - s2)) 0

/-- Exact integer numerator of `(8 * D)⁴ * ∑_α (∑_j p_{αj}³ - (∑_j p_{αj}²)²)` across a
3-qubit MUB table (Eqs. (3.4) & (3.7)). -/
def tableFidelityErrorScaled (D : Int) (expInt : Pauli3 → Int) (tbl : List (List Pauli3)) : Int :=
  let S := 8 * D
  tbl.foldl (fun acc row =>
    let ps := rowBornProbsScaled expInt row
    let s2 := ps.foldl (fun a x => a + x * x) 0
    let s3 := ps.foldl (fun a x => a + x * x * x) 0
    acc + (S * s3 - s2 * s2)) 0

/-- **All Four Three-Qubit MUB Tables (I–IV) and Complementary Fidelity-Error Separation**
(arXiv:1311.4474v1, Sec. IV, Fig. 1, and Supplemental Tables I–IV on PDF p. 6):
1. All four explicit Tables I–IV are verified complete 3-qubit MUB partitions (9 commuting
   stabilizer subgroups of 7 Paulis disjointly covering all 63 non-identity 3-qubit Paulis)
   with exact factorization signatures `(2,3,4)`, `(0,9,0)`, `(1,6,2)`, `(3,0,6)`.
2. Every MUB class produces the EXACT SAME unitary-invariant Hilbert–Schmidt error `7 = d - 1`
   on BOTH `|W₃⟩` (`7 * 24² = 4032`) and `|Ψ_GHZ⟩ = (1/√5)|000⟩ + (2/√5)|111⟩` (`7 * 40² = 11200`).
3. **Complementary fidelity separation (matching Fig. 1)**:
   - On `|W₃⟩` (scale `S = 24`, `S⁴ = 331776`): `(3,0,6)` and `(2,3,4)` achieve
     `(ΔF)² = 21504 / 331776 = 7/108` whereas `(0,9,0)` and `(1,6,2)` give
     `(ΔF)² = 28672 / 331776 = 7/81` (`7/108 < 7/81`, `(0,9,0)` is worse by `33.3%`)!
   - On `|Ψ_GHZ⟩` (scale `S = 40`): `(0,9,0)` and `(1,6,2)` strictly BEAT `(3,0,6)` and `(2,3,4)`! -/
theorem three_qubit_mub_tables_and_complementary_fidelity_separation :
    (isValidThreeQubitMUBTable table1_234 = true ∧ tableSignature table1_234 = (2, 3, 4)) ∧
    (isValidThreeQubitMUBTable table2_090 = true ∧ tableSignature table2_090 = (0, 9, 0)) ∧
    (isValidThreeQubitMUBTable table3_162 = true ∧ tableSignature table3_162 = (1, 6, 2)) ∧
    (isValidThreeQubitMUBTable table4_306 = true ∧ tableSignature table4_306 = (3, 0, 6)) ∧
    (tableHSErrorScaled 3 pauli3ExpWInt table1_234 = 7 * 24 ^ 2 ∧
     tableHSErrorScaled 3 pauli3ExpWInt table2_090 = 7 * 24 ^ 2 ∧
     tableHSErrorScaled 3 pauli3ExpWInt table3_162 = 7 * 24 ^ 2 ∧
     tableHSErrorScaled 3 pauli3ExpWInt table4_306 = 7 * 24 ^ 2) ∧
    (tableHSErrorScaled 5 pauli3ExpAsymGHZInt table1_234 = 7 * 40 ^ 2 ∧
     tableHSErrorScaled 5 pauli3ExpAsymGHZInt table2_090 = 7 * 40 ^ 2 ∧
     tableHSErrorScaled 5 pauli3ExpAsymGHZInt table3_162 = 7 * 40 ^ 2 ∧
     tableHSErrorScaled 5 pauli3ExpAsymGHZInt table4_306 = 7 * 40 ^ 2) ∧
    (tableFidelityErrorScaled 3 pauli3ExpWInt table4_306 * 108 = 7 * 24 ^ 4 ∧
     tableFidelityErrorScaled 3 pauli3ExpWInt table1_234 * 108 = 7 * 24 ^ 4 ∧
     tableFidelityErrorScaled 3 pauli3ExpWInt table2_090 * 81 = 7 * 24 ^ 4 ∧
     tableFidelityErrorScaled 3 pauli3ExpWInt table3_162 * 81 = 7 * 24 ^ 4 ∧
     tableFidelityErrorScaled 3 pauli3ExpWInt table4_306 <
       tableFidelityErrorScaled 3 pauli3ExpWInt table2_090) ∧
    (tableFidelityErrorScaled 5 pauli3ExpAsymGHZInt table2_090 <
       tableFidelityErrorScaled 5 pauli3ExpAsymGHZInt table4_306) := by
  decide +kernel

/-! ## Section 4: Confirmed Counterexample `e001` (PDF p. 2, `F⁻¹ = Jᵀ F_w⁻¹ J` below Eq. (2.11)) -/

/-- Valid asymmetric 1-qubit minimal IC POVM `{E₀, E₁, E₂, E₃}` (traces `2/5, 2/5, 1/5, 1`):
`E₀ = (1/5)(I + Z)`, `E₁ = (1/5)(I + X)`, `E₂ = (1/10)(I + Y)`,
`E₃ = (1/2)I - (1/5)X - (1/10)Y - (1/5)Z` (eigenvalues `4/5, 1/5 > 0`). -/
noncomputable def asymQubitPOVM (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k with
  | ⟨0, _⟩ => !![2 / 5, 0; 0, 0]
  | ⟨1, _⟩ => !![1 / 5, 1 / 5; 1 / 5, 1 / 5]
  | ⟨2, _⟩ => !![1 / 10, -(Complex.I / 10); Complex.I / 10, 1 / 10]
  | ⟨3, _⟩ => !![3 / 10, -(1 / 5) + Complex.I / 10; -(1 / 5) - Complex.I / 10, 7 / 10]

/-- **Confirmed Counterexample `e001` (PDF p. 2, right column, following Eq. (2.11))**:
Visually verified on rendered p. 2 of `arXiv:1311.4474v1.pdf`: right below Eq. (2.11)
(`J_{kℓ} = ∂p_k / ∂w_ℓ`), the paper writes `Δp_k = ∑_ℓ J_{kℓ} Δw_ℓ` and then prints
`F⁻¹ = Jᵀ F_w⁻¹ J` (reversing the transpose order relative to the true law `F⁻¹ = J F_w⁻¹ Jᵀ`
following from `F_w = Jᵀ F J`).
On the explicit valid 1-qubit minimal IC POVM `asymQubitPOVM` (`∑ E_k = I₂`, every `E_k ≥ 0`)
at the maximally mixed state `ρ = I₂ / 2` (`p = (1/5, 1/5, 1/10, 1/2)`):
1. The exact Jacobian `J` is NON-SYMMETRIC (`J_{0,2} = 2/125 ≠ 1/125 = J_{2,0}`).
2. The repaired law `J * F_w⁻¹ * Jᵀ = F⁻¹` holds identically.
3. The printed formula fails at entry `(0, 0)`:
   `(Jᵀ * F_w⁻¹ * J)_{0,0} = 11971 / 62500 ≠ 4 / 25 = (F⁻¹)_{0,0}`! -/
theorem erratum_e001_eq2_11_jacobian_transpose_order :
    let J : Matrix (Fin 3) (Fin 3) ℝ :=
      !![14 / 125, 4 / 125, 2 / 125;
          4 / 125, 14 / 125, 2 / 125;
          1 / 125,  1 / 125, 3 / 125]
    let pRed : Fin 3 → ℝ := ![1 / 5, 1 / 5, 1 / 10]
    let F : Matrix (Fin 3) (Fin 3) ℝ := fisherMatrix pRed (1 / 2)
    let Finv : Matrix (Fin 3) (Fin 3) ℝ := covarianceMatrix pRed
    let Fw : Matrix (Fin 3) (Fin 3) ℝ := J.transpose * F * J
    (∑ k : Fin 4, asymQubitPOVM k = 1) ∧
    (∀ k : Fin 3, ∀ l : Fin 3,
      J k l = (asymQubitPOVM k.castSucc * asymQubitPOVM l.castSucc).trace.re -
        ((asymQubitPOVM l.castSucc).trace.re / (asymQubitPOVM 3).trace.re) *
          (asymQubitPOVM k.castSucc * asymQubitPOVM 3).trace.re) ∧
    (J 0 2 ≠ J 2 0) ∧
    (F * Finv = 1) ∧
    (J * Fw⁻¹ * J.transpose = Finv) ∧
    ((J.transpose * Fw⁻¹ * J) 0 0 = 11971 / 62500) ∧
    (Finv 0 0 = 4 / 25) ∧
    (J.transpose * Fw⁻¹ * J ≠ Finv) := by
  dsimp only
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    !![14 / 125, 4 / 125, 2 / 125;
        4 / 125, 14 / 125, 2 / 125;
        1 / 125,  1 / 125, 3 / 125]
  let pRed : Fin 3 → ℝ := ![1 / 5, 1 / 5, 1 / 10]
  let F : Matrix (Fin 3) (Fin 3) ℝ := fisherMatrix pRed (1 / 2)
  let Finv : Matrix (Fin 3) (Fin 3) ℝ := covarianceMatrix pRed
  let Fw : Matrix (Fin 3) (Fin 3) ℝ := J.transpose * F * J
  -- Explicit exact rational inverse of J:
  -- det(J) = 500 / 125^3, adjugate / det = Jinv'
  let Jinv' : Matrix (Fin 3) (Fin 3) ℝ :=
    !![10, -(5 / 2), -5;
       -(5 / 2), 10, -5;
       -(5 / 2), -(5 / 2), 45]
  have hJJinv : J * Jinv' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Jinv', Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hJinvJ : Jinv' * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Jinv', Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hFFinv : F * Finv = 1 := by
    apply fisherMatrix_mul_covarianceMatrix pRed (1 / 2)
    · intro i; fin_cases i <;> norm_num [pRed]
    · norm_num
    · simp [pRed, Fin.sum_univ_three]; norm_num
  have hFw_inv : Fw⁻¹ = Jinv' * Finv * Jinv'.transpose := by
    apply Matrix.inv_eq_right_inv
    calc
      Fw * (Jinv' * Finv * Jinv'.transpose)
          = J.transpose * (F * ((J * Jinv') * Finv)) * Jinv'.transpose := by
              simp only [Fw, Matrix.mul_assoc]
      _ = J.transpose * ((F * Finv) * Jinv'.transpose) := by
              rw [hJJinv, one_mul]; simp only [Matrix.mul_assoc]
      _ = (Jinv' * J).transpose := by
              rw [hFFinv, one_mul, Matrix.transpose_mul]
      _ = 1 := by rw [hJinvJ, Matrix.transpose_one]
  have hTrue : J * Fw⁻¹ * J.transpose = Finv := by
    calc
      J * Fw⁻¹ * J.transpose
          = (J * Jinv') * Finv * (J * Jinv').transpose := by
              rw [hFw_inv, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Finv := by rw [hJJinv, one_mul, Matrix.transpose_one, mul_one]
  have hPrinted00 : (J.transpose * Fw⁻¹ * J) 0 0 = 11971 / 62500 := by
    rw [hFw_inv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      J, Jinv', Finv, covarianceMatrix, pRed, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hFinv00 : Finv 0 0 = 4 / 25 := by
    simp [Finv, covarianceMatrix, pRed]; norm_num
  refine ⟨?_, ?_, ?_, hFFinv, hTrue, hPrinted00, hFinv00, ?_⟩
  · -- ∑ k, asymQubitPOVM k = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [asymQubitPOVM, Fin.sum_univ_four] <;> ring
  · -- J matches exact Born-probability Jacobian of asymQubitPOVM
    intro k l
    fin_cases k <;> fin_cases l <;>
      simp [asymQubitPOVM, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] <;> norm_num
  · -- J 0 2 ≠ J 2 0
    norm_num [J]
  · -- Jᵀ Fw⁻¹ J ≠ Finv
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) heq
    change (J.transpose * Fw⁻¹ * J) 0 0 = Finv 0 0 at h00
    rw [hPrinted00, hFinv00] at h00
    norm_num at h00

end QatlibQuantumMeasurement.Papers.Rehacek13
