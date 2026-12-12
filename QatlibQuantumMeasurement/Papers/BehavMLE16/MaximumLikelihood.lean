module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.BehavMLE16

open scoped ComplexOrder

/-- The positive part `(x)₊ = max x 0`. -/
public def trunc (x : ℝ) : ℝ := max x 0

/-- The vector of truncated shifts `x_i(q) = (a_i − q)₊` used by the
truncation algorithm of Ref. [24]. -/
public def truncated {ι : Type*} (a : ι → ℝ) (q : ℝ) (i : ι) : ℝ := max (a i - q) 0

/-- The isotropic Gaussian log-likelihood of Eq. (1) in a real matrix basis,
with the additive normalization dropped:
`ℓ(ρ) = −(1/2) ∑_{jk} (ρ̂_{jk} − ρ_{jk})²`. -/
public noncomputable def loglik {ι : Type*} [Fintype ι] (rhoHat rho : Matrix ι ι ℝ) : ℝ :=
  -(1 / 2) * ∑ j : ι, ∑ k : ι, (rhoHat j k - rho j k) ^ 2

/-- The per-entry log-likelihood-ratio contribution `λ_{jk}` of Eq. (7). -/
public noncomputable def lamjk {ι : Type*} (eps : ℝ) (rho rhoHat : Matrix ι ι ℝ)
    (j k : ι) : ℝ :=
  (eps ^ 2)⁻¹ * (rhoHat j k - rho j k) ^ 2

/-- The log-likelihood ratio `λ = ε⁻² Tr[(ρ̂ − ρ)²]` of Eq. (7), written as a
sum over matrix elements. -/
public noncomputable def lam {ι : Type*} [Fintype ι] (eps : ℝ)
    (rho rhoHat : Matrix ι ι ℝ) : ℝ :=
  (eps ^ 2)⁻¹ * ∑ j : ι, ∑ k : ι, (rhoHat j k - rho j k) ^ 2

/-- The Gaussian log-likelihood with isotropic covariance `ε²`, in the form
used in Eq. (1). -/
public noncomputable def gaussianLoglik {ι : Type*} [Fintype ι] (eps : ℝ)
    (rhoHat rho : Matrix ι ι ℝ) : ℝ :=
  -(1 / 2) * ((eps ^ 2)⁻¹ * ∑ j : ι, ∑ k : ι, (rhoHat j k - rho j k) ^ 2)

/-- Eq. (1) and Eq. (7): the log-likelihood ratio `−2ℓ(ρ₀)`, measured against
the unconstrained maximum at `ρ̂`, equals `ε⁻² ∑_{jk} (ρ̂_{jk} − ρ₀_{jk})²`. -/
public theorem neg_two_gaussianLoglik_eq_lam {ι : Type*} [Fintype ι] (eps : ℝ)
    (rho0 rhoHat : Matrix ι ι ℝ) :
    -2 * gaussianLoglik eps rhoHat rho0 = lam eps rho0 rhoHat := by
  simp only [gaussianLoglik, lam]
  ring

/-- Eq. (7): `λ = ∑_{jk} λ_{jk}`. -/
public theorem lam_eq_sum_lamjk {ι : Type*} [Fintype ι] (eps : ℝ)
    (rho rhoHat : Matrix ι ι ℝ) :
    lam eps rho rhoHat = ∑ j : ι, ∑ k : ι, lamjk eps rho rhoHat j k := by
  simp only [lam, lamjk, Finset.mul_sum]

/-- Eq. (1): the isotropic Gaussian log-likelihood is concave along segments
of the state space, `ℓ(tρ + (1−t)σ) ≥ tℓ(ρ) + (1−t)ℓ(σ)` for `0 ≤ t ≤ 1`. -/
public theorem loglik_concave {ι : Type*} [Fintype ι] (rhoHat : Matrix ι ι ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (rho sigma : Matrix ι ι ℝ) :
    t * loglik rhoHat rho + (1 - t) * loglik rhoHat sigma ≤
      loglik rhoHat (t • rho + (1 - t) • sigma) := by
  have hpt : ∀ x y a : ℝ,
      (a - (t * x + (1 - t) * y)) ^ 2 ≤
        t * (a - x) ^ 2 + (1 - t) * (a - y) ^ 2 := by
    intro x y a
    have hprod : 0 ≤ t * (1 - t) * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg (x - y))
    have hident : t * (a - x) ^ 2 + (1 - t) * (a - y) ^ 2
        - (a - (t * x + (1 - t) * y)) ^ 2 = t * (1 - t) * (x - y) ^ 2 := by
      ring
    nlinarith [hprod, hident]
  have hinner : ∀ j : ι,
      ∑ k : ι, (rhoHat j k - (t * rho j k + (1 - t) * sigma j k)) ^ 2
        ≤ t * (∑ k : ι, (rhoHat j k - rho j k) ^ 2)
          + (1 - t) * (∑ k : ι, (rhoHat j k - sigma j k) ^ 2) := by
    intro j
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    exact hpt (rho j k) (sigma j k) (rhoHat j k)
  have hmain :
      ∑ j : ι, ∑ k : ι, (rhoHat j k - (t * rho j k + (1 - t) * sigma j k)) ^ 2
        ≤ t * (∑ j : ι, ∑ k : ι, (rhoHat j k - rho j k) ^ 2)
          + (1 - t) * (∑ j : ι, ∑ k : ι, (rhoHat j k - sigma j k) ^ 2) := by
    calc
      (∑ j : ι, ∑ k : ι,
          (rhoHat j k - (t * rho j k + (1 - t) * sigma j k)) ^ 2) ≤
          ∑ j : ι, (t * (∑ k : ι, (rhoHat j k - rho j k) ^ 2)
              + (1 - t) * (∑ k : ι, (rhoHat j k - sigma j k) ^ 2)) :=
            Finset.sum_le_sum (fun j _ => hinner j)
      _ = t * (∑ j : ι, ∑ k : ι, (rhoHat j k - rho j k) ^ 2)
            + (1 - t) * (∑ j : ι, ∑ k : ι, (rhoHat j k - sigma j k) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [loglik, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  nlinarith [hmain]

/-- KKT stationarity for the truncation optimum of Eq. (2): the positive part
decomposes as `x = (a − q) + Λ` with `Λ = (a − q)₊ − (a − q)`. -/
public theorem trunc_kkt_decomposition (a q : ℝ) :
    max (a - q) 0 = (a - q) + (max (a - q) 0 - (a - q)) := by
  ring

/-- KKT dual feasibility for Eq. (2): the multiplier
`Λ = (a − q)₊ − (a − q)` is nonnegative. -/
public theorem trunc_sub_nonneg (a q : ℝ) :
    0 ≤ max (a - q) 0 - (a - q) := by
  rcases le_or_gt (a - q) 0 with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left (le_of_lt h)]
    linarith

/-- KKT complementary slackness for Eq. (2): `Λ x = 0` for
`x = (a − q)₊` and `Λ = (a − q)₊ − (a − q)`. -/
public theorem trunc_compl_slack (a q : ℝ) :
    (max (a - q) 0 - (a - q)) * max (a - q) 0 = 0 := by
  rcases le_or_gt (a - q) 0 with h | h
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left (le_of_lt h)]
    ring

/-- Boundary bias identity for the truncation algorithm of Eq. (2) and
Ref. [24]: the truncated estimate satisfies `(a − q)₊ − a = −min a q`, so the
bias of each eigenvalue is the clipped value. -/
public theorem trunc_sub_eq_neg_min (a q : ℝ) :
    max (a - q) 0 - a = -min a q := by
  rcases le_or_gt q a with h | h
  · have h1 : 0 ≤ a - q := by linarith
    rw [max_eq_left h1, min_eq_right h]
    ring
  · have h1 : a - q ≤ 0 := by linarith
    rw [max_eq_right h1, min_eq_left (le_of_lt h)]
    ring

/-- Eq. (2) and the truncation algorithm of Ref. [24]: if `x i = (a i − q)₊`
and `∑ x = 1`, then `x` minimizes `∑ (a i − x i)²` over all nonnegative `y`
with `∑ y = 1`. -/
public theorem truncation_minimizes {ι : Type*} [Fintype ι]
    (a x : ι → ℝ) (q : ℝ)
    (hx : ∀ i, x i = max (a i - q) 0) (hxsum : ∑ i : ι, x i = 1)
    (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (hysum : ∑ i : ι, y i = 1) :
    ∑ i : ι, (a i - x i) ^ 2 ≤ ∑ i : ι, (a i - y i) ^ 2 := by
  have hpt : ∀ i : ι, q * (x i - y i) ≤ (x i - y i) * (a i - x i) := by
    intro i
    rcases le_or_gt (a i - q) 0 with h | h
    · have hxi : x i = 0 := by rw [hx i, max_eq_right h]
      have hai : a i ≤ q := by linarith
      rw [hxi]
      nlinarith [mul_nonneg (sub_nonneg.mpr hai) (hy i)]
    · have hxi : x i = a i - q := by rw [hx i, max_eq_left (le_of_lt h)]
      rw [hxi]
      have hEq : q * ((a i - q) - y i) = ((a i - q) - y i) * (a i - (a i - q)) := by
        ring
      exact le_of_eq hEq
  have hsum_pt : ∑ i : ι, q * (x i - y i) ≤ ∑ i : ι, (x i - y i) * (a i - x i) :=
    Finset.sum_le_sum (fun i _ => hpt i)
  have hzero : ∑ i : ι, q * (x i - y i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hxsum, hysum]
    ring
  have hC : 0 ≤ ∑ i : ι, (x i - y i) * (a i - x i) := by linarith
  have hquad : ∀ i : ι, (a i - y i) ^ 2 =
      (a i - x i) ^ 2 + 2 * ((x i - y i) * (a i - x i)) + (x i - y i) ^ 2 := by
    intro i
    ring
  have hdecomp : ∑ i : ι, (a i - y i) ^ 2 =
      (∑ i : ι, (a i - x i) ^ 2) + 2 * (∑ i : ι, (x i - y i) * (a i - x i))
        + (∑ i : ι, (x i - y i) ^ 2) := by
    calc
      ∑ i : ι, (a i - y i) ^ 2 =
          ∑ i : ι,
              ((a i - x i) ^ 2 + 2 * ((x i - y i) * (a i - x i)) + (x i - y i) ^ 2) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hquad i]
      _ = (∑ i : ι, (a i - x i) ^ 2) + 2 * (∑ i : ι, (x i - y i) * (a i - x i))
            + (∑ i : ι, (x i - y i) ^ 2) := by
              simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hD : 0 ≤ ∑ i : ι, (x i - y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (x i - y i))
  linarith

/-- Rank–nullity bookkeeping below Eq. (8): for a rank-`r` state in dimension
`d`, the kernel dimension `N = d − r` satisfies `r + N = d`. -/
public theorem rank_add_kernel (r d : ℕ) (hrd : r ≤ d) : r + (d - r) = d :=
  Nat.add_sub_of_le hrd

/-- The count of "L" matrix elements below Eq. (9): `2rd − r(r+1)` equals the
`r(r−1)` off-diagonal support entries plus the `2r(d−r)` support–kernel entries. -/
public theorem l_card_eq (r d : ℤ) :
    2 * r * d - r * (r + 1) = r * (r - 1) + 2 * r * (d - r) := by
  ring

/-- The model `M_d` of Eq. (4): a density matrix is positive semidefinite with
unit trace. -/
public def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : Matrix ι ι ℂ) : Prop :=
  Matrix.PosSemidef rho ∧ Matrix.trace rho = 1

/-- KKT conditions for the constrained least-squares problem of Eq. (2):
feasibility of `ρ`, a positive semidefinite multiplier `Λ` with `Λ ρ = 0`,
and stationarity `ρ = ρ̂ − q 1l + Λ`. -/
public def IsKKTPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rhoHat rho Lambda : Matrix ι ι ℂ) (q : ℝ) : Prop :=
  Matrix.PosSemidef rho ∧ Matrix.trace rho = 1 ∧ Matrix.PosSemidef Lambda ∧
    Lambda * rho = 0 ∧ rho = rhoHat - (q : ℂ) • (1 : Matrix ι ι ℂ) + Lambda

/-- The kernel dimension `N = d − r` of a rank-`r` state in dimension `d`
(Eqs. (8)–(10)). -/
public noncomputable def kernelDim (r d : ℕ) : ℝ := (d : ℝ) - (r : ℝ)

/-- The "L" contribution `2rd − r(r+1)` to the expected loglikelihood ratio
(below Eq. (9)). -/
public noncomputable def expectedL (r d : ℕ) : ℝ :=
  2 * (r : ℝ) * (d : ℝ) - (r : ℝ) * ((r : ℝ) + 1)

/-- The "kite" contribution to Eq. (10), with the angular factor
`φ = π/2 − arcsin(q/(2√N))` kept as a parameter. -/
public noncomputable def expectedKite (r d : ℕ) (q phi : ℝ) : ℝ :=
  (r : ℝ) + (r : ℝ) * q ^ 2
    + (kernelDim r d * (kernelDim r d + q ^ 2) / Real.pi) * phi
    - q * (q ^ 2 + 26 * kernelDim r d) / (24 * Real.pi)
        * Real.sqrt (4 * kernelDim r d - q ^ 2)

/-- Eq. (10): the expected loglikelihood ratio (complexity penalty) is the sum
of the L and kite contributions, with `N = d − r` and `q` from Eq. (8). -/
public noncomputable def expectedLambda (r d : ℕ) (q phi : ℝ) : ℝ :=
  expectedL r d + expectedKite r d q phi

end QatlibQuantumMeasurement.Papers.BehavMLE16
