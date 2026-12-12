module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.Tactic.Ring
public import QuantumInfo.ForMathlib.Matrix

@[expose] public section

/-!
# Distinct states with the same reduced density matrices

Class A and the finite product-mixture construction in Appendix C of
arXiv:1604.02046v1.
-/

namespace QatlibQuantumMeasurement.Papers.ReducedTomo16

open Matrix
open scoped Kronecker ComplexOrder

variable {L R : Type*} [Fintype R]

private theorem right_kron (A : Matrix L L ℂ) (B : Matrix R R ℂ) :
    (A ⊗ₖ B).traceRight = B.trace • A := by
  ext i j
  change ∑ k, A i j * B k k = B.trace * A i j
  rw [← Finset.mul_sum, mul_comm]
  rfl

/-- The state matrix of two coherent GHZ branches across a split, written
as the four outer products in the computational basis. -/
public def ghz [DecidableEq L] [DecidableEq R] (l₀ l₁ : L) (r₀ r₁ : R) (a b : ℂ) :
    Matrix (L × R) (L × R) ℂ :=
  (a * star a) • (Matrix.single l₀ l₀ 1 ⊗ₖ Matrix.single r₀ r₀ 1) +
  (a * star b) • (Matrix.single l₀ l₁ 1 ⊗ₖ Matrix.single r₀ r₁ 1) +
  (b * star a) • (Matrix.single l₁ l₀ 1 ⊗ₖ Matrix.single r₁ r₀ 1) +
  (b * star b) • (Matrix.single l₁ l₁ 1 ⊗ₖ Matrix.single r₁ r₁ 1)

omit [Fintype R] in
private theorem single_product [DecidableEq L] [DecidableEq R] (u v i j : L) (p q k l : R) (a b : ℂ) :
    (a * star b) * (Matrix.single u v 1 ⊗ₖ Matrix.single p q 1) (i, k) (j, l) =
      (if u = i ∧ p = k then a else 0) * star (if v = j ∧ q = l then b else 0) := by
  by_cases hui : u = i <;> by_cases hvj : v = j <;>
    by_cases hpk : p = k <;> by_cases hql : q = l <;>
    simp [Matrix.kroneckerMap_apply, hui, hvj, hpk, hql]

omit [Fintype R] in
/-- Class A's matrix is the coherent rank-one branch outer product. -/
public theorem ghz_outer [DecidableEq L] [DecidableEq R] (l₀ l₁ : L) (r₀ r₁ : R)
    (a b : ℂ) :
    ghz l₀ l₁ r₀ r₁ a b =
      let ψ : L × R → ℂ := fun z =>
        (if (l₀, r₀) = z then a else 0) + (if (l₁, r₁) = z then b else 0)
      Matrix.of (fun i j => ψ i * star (ψ j)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [ghz, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    single_product, Prod.mk.injEq, Matrix.of_apply, star_add]
  ring

/-- The reduced state is exactly the diagonal two-branch mixture of Eq. (1). -/
public theorem ghz_right [DecidableEq L] [DecidableEq R] (l₀ l₁ : L) {r₀ r₁ : R}
    (hne : r₀ ≠ r₁) (a b : ℂ) :
    (ghz l₀ l₁ r₀ r₁ a b).traceRight =
      (a * star a) • Matrix.single l₀ l₀ 1 + (b * star b) • Matrix.single l₁ l₁ 1 := by
  simp [ghz, right_kron, hne, hne.symm]

/-- Opposite relative signs produce identical reduced states. -/
public theorem ghz_sign_hidden [DecidableEq L] [DecidableEq R] (l₀ l₁ : L)
    {r₀ r₁ : R} (hne : r₀ ≠ r₁) (a b : ℂ) :
    (ghz l₀ l₁ r₀ r₁ a b).traceRight = (ghz l₀ l₁ r₀ r₁ a (-b)).traceRight := by
  simp [ghz_right l₀ l₁ hne]

/-- The actual finite marginal of the four-copy separable extension in Appendix C.
The two-spin tensor factors in the mixture have trace one. -/
public theorem product_extension_marginal {Q S : Type*} [Fintype Q] [Fintype S]
    (w : S → ℂ) (α : S → Matrix Q Q ℂ) (hα : ∀ k, (α k).trace = 1) :
    (∑ k, w k • ((α k ⊗ₖ α k) ⊗ₖ (α k ⊗ₖ α k))).traceRight =
      ∑ k, w k • (α k ⊗ₖ α k) := by
  ext i j
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  change w k * ((α k i.1 j.1 * α k i.2 j.2) * (α k ⊗ₖ α k).trace) = _
  simp [Matrix.trace_kronecker, hα]

/-- The proposed four-copy extension is a density matrix for a finite
convex decomposition of one-spin density matrices. -/
public theorem product_extension_density {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (w : S → ℝ) (α : S → Matrix Q Q ℂ)
    (hα : ∀ k, (α k).PosSemidef) (htrace : ∀ k, (α k).trace = 1)
    (hw : ∀ k, 0 ≤ w k) (hnorm : ∑ k, w k = 1) :
    let extension := ∑ k, (w k : ℂ) • ((α k ⊗ₖ α k) ⊗ₖ (α k ⊗ₖ α k))
    extension.PosSemidef ∧ extension.trace = 1 := by
  dsimp
  constructor
  · apply Matrix.posSemidef_sum
    intro k _
    have hk := (hα k).PosSemidef_kronecker (hα k)
    exact (hk.PosSemidef_kronecker hk).smul (by exact_mod_cast hw k)
  · simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, htrace, mul_one]
    change (∑ k, (w k : ℂ) * 1) = 1
    simpa only [mul_one] using (show (∑ k, (w k : ℂ)) = 1 by exact_mod_cast hnorm)

end QatlibQuantumMeasurement.Papers.ReducedTomo16
