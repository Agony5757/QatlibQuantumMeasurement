module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import QatlibQuantumMeasurement.Papers.AdaptiveQubit13.BinomialVariance

/-!
# Adaptive Qubit State Tomography: Quadratic Improvement in Worst-Case Infidelity

Formalization of D. H. Mahler, L. A. Rozema, A. Darabi, C. Ferrie,
R. Blume-Kohout, and A. M. Steinberg, *Adaptive quantum state tomography
improves accuracy quadratically*, Phys. Rev. Lett. 111, 183601 (2013),
arXiv:1303.0436v2.

## Main Results

1. **Bloch-Ball Qubit Geometry & Exact Infidelity (Eqs. (1), (3), repaired (6), (7))**:
   We establish the exact upper-hemisphere Euclidean identity
   `1 - F(ρ(r), ρ(s)) = (‖s - r‖² + (√(1 - ‖s‖²) - √(1 - ‖r‖²))²) / 4`,
   exact pure-state linearity `1 - F = (1 - r · s) / 2` (Eq. (7)), and the exact
   second-order interior expansion `1 - F(ρ, ρ + ε Δ) / ε² → (1/2) ∑ |Δ_{ij}|² / (λ_i + λ_j)`
   (repaired Eq. (6)).
2. **Exact Binomial Sampling & Static Pauli Lower Bound (Eqs. (4), repaired (5))**:
   We prove exact 1st, 2nd, and 4th central binomial moments and prove a rigorous
   finite-sample worst-case lower bound `𝔼[1 - F] ≥ c / √N` for static Pauli
   linear-inversion/projection tomography on the off-axis pure state
   `r = (1/√3, 1/√3, 1/√3)`, contrasted with `O(1/N)` when aligned with a Pauli axis.
3. **Reduced Two-Stage Adaptive Protocol — Uniform `O(1/N)` Bound (Main Theorem)**:
   Using `N₀ = 3 m₀` copies on `(σ_x, σ_y, σ_z)` and `N₁ = N - N₀` copies on the
   single adaptive axis `u = r̂₀ / ‖r̂₀‖` (total `3 + 1 = 4` measurement settings),
   we prove the exact non-asymptotic uniform bound over ALL physical qubit states:
   `𝔼[1 - F(ρ(r), ρ(r̂_adapt))] ≤ 9 / (4 m₀) + 9 / (4 N₁) = 27 / (4 N₀) + 9 / (4 N₁)`.
   With constant-fraction allocation `N₀ = α N`, this yields uniform `O(1/N)`
   worst-case infidelity for every qubit state. We also formalize the `1/√(N₀(N-N₀))`
   schedule comparison (`α = 1/2` optimality and Bagan's `N₀ = N^(2/3)` `N^(-5/6)` rate)
   and the Supplementary Material `O(E²)` vs `Θ(E)` misalignment scaling.
4. **Confirmed Source Errata (`e001`–`e004`)**:
   Separated from claim proofs: Eq. (5) factor `√(3/(2N))` vs `√(3/N)`, Eq. (6)
   prefactor `1/4` vs `1/2` (and missing `ε²`), Eq. (8) `⟨σ_y⟩ = -1/√2 ≠ +1/√2`,
   and p. 4 unnormalized `|ψ_{3/4}⟩, |ψ_{5/6}⟩` factor `1/2` vs `1/√2`.
-/

namespace QatlibQuantumMeasurement.Papers.AdaptiveQubit13

@[expose] public section

noncomputable section

/-! ### Section 1: Bloch-Ball Qubit Density Matrices and Exact Uhlmann Infidelity -/

/-- A three-dimensional Bloch vector `(r_x, r_y, r_z) ∈ ℝ³`. -/
public abbrev BlochVec := Fin 3 → ℝ

/-- Euclidean inner product on Bloch vectors. -/
public def blochDot (r s : BlochVec) : ℝ :=
  ∑ i : Fin 3, r i * s i

/-- Squared Euclidean norm `‖r‖² = r_x² + r_y² + r_z²` of a Bloch vector. -/
public def blochNormSq (r : BlochVec) : ℝ :=
  blochDot r r

/-- Physicality predicate for a qubit Bloch vector: `‖r‖² ≤ 1`. -/
public def IsPhysicalBloch (r : BlochVec) : Prop :=
  blochNormSq r ≤ 1

/-- Purity predicate for a qubit Bloch vector: `‖r‖² = 1`. -/
public def IsPureBloch (r : BlochVec) : Prop :=
  blochNormSq r = 1

/-- Eq. (3): Qubit density matrix `ρ(r) = (1/2)(I + r_x σ_x + r_y σ_y + r_z σ_z)`. -/
public def qubitDensity (r : BlochVec) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 + r 2 : ℝ) / 2 : ℂ), (((r 0 : ℂ) - Complex.I * (r 1 : ℂ)) / 2);
     (((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) / 2), ((1 - r 2 : ℝ) / 2 : ℂ)]

/-- Closed-form two-qubit-level Uhlmann fidelity `F(ρ(r), ρ(s))` in Bloch coordinates,
matching `Tr(ρ(r) ρ(s)) + 2 √(det ρ(r) · det ρ(s))`. -/
public def qubitFidelity (r s : BlochVec) : ℝ :=
  (1 + blochDot r s + Real.sqrt ((1 - blochNormSq r) * (1 - blochNormSq s))) / 2

/-- Eq. (1): Qubit infidelity `1 - F(ρ(r), ρ(s))`. -/
public def qubitInfidelity (r s : BlochVec) : ℝ :=
  1 - qubitFidelity r s

private theorem blochDot_comm (r s : BlochVec) : blochDot r s = blochDot s r := by
  unfold blochDot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem blochNormSq_nonneg (r : BlochVec) : 0 ≤ blochNormSq r := by
  unfold blochNormSq blochDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)

private theorem blochDot_le_normSq_avg (r s : BlochVec) :
    2 * blochDot r s ≤ blochNormSq r + blochNormSq s := by
  unfold blochNormSq blochDot
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (r 0 - s 0), sq_nonneg (r 1 - s 1), sq_nonneg (r 2 - s 2)]

private theorem blochDot_sq_le (r s : BlochVec) :
    (blochDot r s) ^ 2 ≤ blochNormSq r * blochNormSq s := by
  unfold blochNormSq blochDot
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (r 0 * s 1 - r 1 * s 0),
    sq_nonneg (r 0 * s 2 - r 2 * s 0),
    sq_nonneg (r 1 * s 2 - r 2 * s 1)]

/-- Every Bloch-ball density matrix `ρ(r)` is Hermitian. -/
public theorem qubitDensity_isHermitian (r : BlochVec) :
    Matrix.IsHermitian (qubitDensity r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitDensity, Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- Every Bloch-ball density matrix `ρ(r)` has unit trace. -/
public theorem qubitDensity_trace (r : BlochVec) :
    Matrix.trace (qubitDensity r) = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, qubitDensity,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- The determinant of `ρ(r)` equals `(1 - ‖r‖²) / 4`. -/
public theorem qubitDensity_det (r : BlochVec) :
    Matrix.det (qubitDensity r) = (((1 - blochNormSq r) / 4 : ℝ) : ℂ) := by
  simp only [Matrix.det_fin_two, qubitDensity, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, blochNormSq, blochDot, Fin.sum_univ_three]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination ((r 1 : ℂ) ^ 2 / 4) * hI

/-- The Hilbert-Schmidt inner product `Tr(ρ(r) ρ(s))` equals `(1 + r · s) / 2`. -/
public theorem qubitDensity_trace_mul (r s : BlochVec) :
    Matrix.trace (qubitDensity r * qubitDensity s) = (((1 + blochDot r s) / 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    qubitDensity, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    blochDot, Fin.sum_univ_three]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -((r 1 : ℂ) * (s 1 : ℂ) / 2) * hI

/-- Exact 2×2 Uhlmann fidelity representation: `F(ρ(r), ρ(s)) = Re Tr(ρ(r)ρ(s)) + 2 √(Re det ρ(r) · Re det ρ(s))`. -/
public theorem qubitFidelity_eq_trace_add_two_sqrt_det (r s : BlochVec) :
    qubitFidelity r s =
      (Matrix.trace (qubitDensity r * qubitDensity s)).re +
        2 * Real.sqrt ((Matrix.det (qubitDensity r)).re * (Matrix.det (qubitDensity s)).re) := by
  rw [qubitDensity_trace_mul, qubitDensity_det, qubitDensity_det]
  simp only [Complex.ofReal_re]
  unfold qubitFidelity
  have hfac : ((1 - blochNormSq r) / 4) * ((1 - blochNormSq s) / 4) =
      (1 / 4 : ℝ) ^ 2 * ((1 - blochNormSq r) * (1 - blochNormSq s)) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg (1 / 4 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  ring

/-- Exact upper-hemisphere Euclidean identity for qubit infidelity:
for every pair of physical Bloch vectors `r, s`,
`1 - F(ρ(r), ρ(s)) = (‖s - r‖² + (√(1 - ‖s‖²) - √(1 - ‖r‖²))²) / 4`. -/
public theorem qubitInfidelity_eq_hemisphere_sq {r s : BlochVec}
    (hr : IsPhysicalBloch r) (hs : IsPhysicalBloch s) :
    qubitInfidelity r s =
      (blochNormSq (fun i => s i - r i) +
        (Real.sqrt (1 - blochNormSq s) - Real.sqrt (1 - blochNormSq r)) ^ 2) / 4 := by
  have hr' : 0 ≤ 1 - blochNormSq r := sub_nonneg.mpr hr
  have hs' : 0 ≤ 1 - blochNormSq s := sub_nonneg.mpr hs
  have hdiff : blochNormSq (fun i => s i - r i) =
      blochNormSq s + blochNormSq r - 2 * blochDot r s := by
    unfold blochNormSq blochDot
    simp only [Fin.sum_univ_three]
    ring
  have hsq : (Real.sqrt (1 - blochNormSq s) - Real.sqrt (1 - blochNormSq r)) ^ 2 =
      (1 - blochNormSq s) + (1 - blochNormSq r) -
        2 * Real.sqrt ((1 - blochNormSq r) * (1 - blochNormSq s)) := by
    have hmul : Real.sqrt (1 - blochNormSq s) * Real.sqrt (1 - blochNormSq r) =
        Real.sqrt ((1 - blochNormSq r) * (1 - blochNormSq s)) := by
      rw [← Real.sqrt_mul hs', mul_comm]
    nlinarith [Real.sq_sqrt hs', Real.sq_sqrt hr', hmul]
  unfold qubitInfidelity qubitFidelity
  rw [hdiff, hsq]
  ring

/-- Qubit infidelity is nonnegative for all physical Bloch vectors. -/
public theorem qubitInfidelity_nonneg {r s : BlochVec}
    (hr : IsPhysicalBloch r) (hs : IsPhysicalBloch s) :
    0 ≤ qubitInfidelity r s := by
  rw [qubitInfidelity_eq_hemisphere_sq hr hs]
  have h1 := blochNormSq_nonneg (fun i => s i - r i)
  have h2 := sq_nonneg (Real.sqrt (1 - blochNormSq s) - Real.sqrt (1 - blochNormSq r))
  linarith

/-- Qubit infidelity is at most `1` for all physical Bloch vectors. -/
public theorem qubitInfidelity_le_one {r s : BlochVec}
    (hr : IsPhysicalBloch r) (hs : IsPhysicalBloch s) :
    qubitInfidelity r s ≤ 1 := by
  unfold qubitInfidelity qubitFidelity
  unfold IsPhysicalBloch at hr hs
  have hcs := blochDot_sq_le r s
  have hr0 := blochNormSq_nonneg r
  have hs0 := blochNormSq_nonneg s
  have hprod : blochNormSq r * blochNormSq s ≤ 1 := by nlinarith
  have hdot : -1 ≤ blochDot r s := by nlinarith [sq_nonneg (blochDot r s + 1)]
  have hsq : 0 ≤ Real.sqrt ((1 - blochNormSq r) * (1 - blochNormSq s)) := Real.sqrt_nonneg _
  linarith

/-- Eq. (7): For any pure qubit state (`‖r‖² = 1`), infidelity is exact and linear
in the radial discrepancy `1 - r · s`: `1 - F(ρ(r), ρ(s)) = (1 - r · s) / 2`. -/
public theorem qubitInfidelity_pure_exact {r s : BlochVec}
    (hr : IsPureBloch r) :
    qubitInfidelity r s = (1 - blochDot r s) / 2 := by
  unfold qubitInfidelity qubitFidelity
  have hr0 : 1 - blochNormSq r = 0 := by
    unfold IsPureBloch at hr
    linarith
  rw [hr0, zero_mul, Real.sqrt_zero]
  ring

/-- Repaired Eq. (6): For any strictly interior qubit state (`‖r‖² < 1`) and
perturbation direction `v : BlochVec`, the exact second-order infidelity limit is
`lim_{ε → 0} (1 - F(ρ(r), ρ(r + ε v))) / ε² = (‖v‖² + (r · v)² / (1 - ‖r‖²)) / 4`,
which equals `(1/2) ∑_{i,j} |⟨i|Δ|j⟩|² / (λ_i + λ_j)` (with prefactor `1/2`, not `1/4`). -/
public theorem qubitInfidelity_second_order_exact {r : BlochVec}
    (hr : blochNormSq r < 1) (v : BlochVec) :
    Filter.Tendsto
      (fun ε : ℝ => qubitInfidelity r (fun i => r i + ε * v i) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((blochNormSq v + (blochDot r v) ^ 2 / (1 - blochNormSq r)) / 4)) := by
  let a : ℝ := 1 - blochNormSq r
  have ha : 0 < a := sub_pos.mpr hr
  let g : ℝ → ℝ := fun ε => 1 - blochNormSq (fun i => r i + ε * v i)
  have hg_eq : ∀ ε, g ε = a - 2 * blochDot r v * ε - blochNormSq v * ε ^ 2 := by
    intro ε
    change 1 - blochNormSq (fun i => r i + ε * v i) =
      (1 - blochNormSq r) - 2 * blochDot r v * ε - blochNormSq v * ε ^ 2
    unfold blochNormSq blochDot
    simp only [Fin.sum_univ_three]
    ring
  have hg_cont : Continuous g := by
    have : g = fun ε => a - 2 * blochDot r v * ε - blochNormSq v * ε ^ 2 := funext hg_eq
    rw [this]
    fun_prop
  have hg0 : g 0 = a := by simp [hg_eq]
  have hsqrt_tendsto : Filter.Tendsto (fun ε => Real.sqrt (g ε) + Real.sqrt a)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * Real.sqrt a)) := by
    have h1 : Filter.Tendsto (fun ε => Real.sqrt (g ε) + Real.sqrt a)
        (nhds 0) (nhds (Real.sqrt (g 0) + Real.sqrt a)) :=
      ((Real.continuous_sqrt.comp hg_cont).add continuous_const).tendsto 0
    rw [hg0, show Real.sqrt a + Real.sqrt a = 2 * Real.sqrt a by ring] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hnum_tendsto : Filter.Tendsto
      (fun ε : ℝ => -(2 * blochDot r v + blochNormSq v * ε))
      (nhdsWithin 0 {0}ᶜ) (nhds (-(2 * blochDot r v))) := by
    have hcont : Continuous (fun ε : ℝ => -(2 * blochDot r v + blochNormSq v * ε)) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2sa_ne : 2 * Real.sqrt a ≠ 0 := by positivity
  have hratio : Filter.Tendsto
      (fun ε : ℝ => -(2 * blochDot r v + blochNormSq v * ε) / (Real.sqrt (g ε) + Real.sqrt a))
      (nhdsWithin 0 {0}ᶜ) (nhds (-(2 * blochDot r v) / (2 * Real.sqrt a))) :=
    hnum_tendsto.div hsqrt_tendsto h2sa_ne
  have hsq_tendsto : Filter.Tendsto
      (fun ε : ℝ =>
        (blochNormSq v +
          (-(2 * blochDot r v + blochNormSq v * ε) / (Real.sqrt (g ε) + Real.sqrt a)) ^ 2) / 4)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((blochNormSq v + (-(2 * blochDot r v) / (2 * Real.sqrt a)) ^ 2) / 4)) := by
    exact ((tendsto_const_nhds.add (hratio.pow 2)).div_const 4)
  have hlim_eq :
      (blochNormSq v + (-(2 * blochDot r v) / (2 * Real.sqrt a)) ^ 2) / 4 =
        (blochNormSq v + (blochDot r v) ^ 2 / a) / 4 := by
    have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have hsa_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    field_simp [hsa_ne]
    nlinarith [hsqa]
  rw [hlim_eq] at hsq_tendsto
  have hpos_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, 0 < g ε := by
    have hopen : IsOpen {ε : ℝ | 0 < g ε} := isOpen_lt continuous_const hg_cont
    have hmem : {ε : ℝ | 0 < g ε} ∈ nhds (0 : ℝ) := hopen.mem_nhds (by simpa [hg0] using ha)
    exact Filter.eventually_of_mem (nhdsWithin_le_nhds hmem) fun _ h => h
  have hne_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, ε ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ hx => hx
  refine Filter.Tendsto.congr' ?_ hsq_tendsto
  filter_upwards [hpos_ev, hne_ev] with ε hε_pos hε_ne
  have hphys_r : IsPhysicalBloch r := le_of_lt hr
  have hphys_s : IsPhysicalBloch (fun i => r i + ε * v i) := by
    change blochNormSq (fun i => r i + ε * v i) ≤ 1
    have : 0 < 1 - blochNormSq (fun i => r i + ε * v i) := hε_pos
    linarith
  rw [qubitInfidelity_eq_hemisphere_sq hphys_r hphys_s]
  have hdiff_norm : blochNormSq (fun i => r i + ε * v i - r i) = ε ^ 2 * blochNormSq v := by
    unfold blochNormSq blochDot
    simp only [Fin.sum_univ_three]
    ring
  rw [hdiff_norm]
  have hden_pos : 0 < Real.sqrt (g ε) + Real.sqrt a :=
    add_pos (Real.sqrt_pos.mpr hε_pos) (Real.sqrt_pos.mpr ha)
  have hden_ne : Real.sqrt (g ε) + Real.sqrt a ≠ 0 := ne_of_gt hden_pos
  have hrat : Real.sqrt (g ε) - Real.sqrt a =
      ε * (-(2 * blochDot r v + blochNormSq v * ε)) / (Real.sqrt (g ε) + Real.sqrt a) := by
    rw [eq_div_iff hden_ne]
    have hsq1 : (Real.sqrt (g ε)) ^ 2 = g ε := Real.sq_sqrt (le_of_lt hε_pos)
    have hsq2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have hge : g ε - a = ε * (-(2 * blochDot r v + blochNormSq v * ε)) := by
      rw [hg_eq]; ring
    nlinarith [hsq1, hsq2, hge]
  change (blochNormSq v +
      (-(2 * blochDot r v + blochNormSq v * ε) / (Real.sqrt (g ε) + Real.sqrt a)) ^ 2) / 4 =
    (ε ^ 2 * blochNormSq v + (Real.sqrt (g ε) - Real.sqrt a) ^ 2) / 4 / ε ^ 2
  rw [hrat]
  field_simp [hε_ne, hden_ne]

/-- Eigenbasis formula matching repaired Eq. (6) for any interior qubit state `r = (0, 0, z)`
(`|z| < 1`, eigenvalues `l0 = (1+z)/2, l1 = (1-z)/2`) and perturbation `v`:
`(1/2) ∑_{i,j} |Δ_{ij}|² / (λ_i + λ_j) = (‖v‖² + (r · v)² / (1 - ‖r‖²)) / 4`. -/
public theorem qubit_repaired_eq6_eigenbasis_match (z : ℝ) (hz : z ^ 2 < 1) (v : BlochVec) :
    let l0 := (1 + z) / 2
    let l1 := (1 - z) / 2
    let d00 := (v 2 / 2) ^ 2
    let d11 := (-v 2 / 2) ^ 2
    let d01 := (v 0 ^ 2 + v 1 ^ 2) / 4
    (1 / 2 : ℝ) * (d00 / (l0 + l0) + d11 / (l1 + l1) + d01 / (l0 + l1) + d01 / (l1 + l0)) =
      (blochNormSq v + (blochDot ![0, 0, z] v) ^ 2 / (1 - blochNormSq ![0, 0, z])) / 4 := by
  intro l0 l1 d00 d11 d01
  have h1 : 1 + z ≠ 0 := by nlinarith
  have h2 : 1 - z ≠ 0 := by nlinarith
  have h3 : 1 - z ^ 2 ≠ 0 := by linarith
  have hnorm : blochNormSq ![0, 0, z] = z ^ 2 := by
    unfold blochNormSq blochDot; simp [Fin.sum_univ_three]; ring
  have hdot : blochDot ![0, 0, z] v = z * v 2 := by
    unfold blochDot; simp [Fin.sum_univ_three]
  rw [hnorm, hdot]
  unfold blochNormSq blochDot
  simp only [Fin.sum_univ_three]
  dsimp only [l0, l1, d00, d11, d01]
  field_simp [h1, h2, h3]
  ring

/-- Confirmed erratum `e002` (Eq. (6), PDF p. 2): for the maximally mixed state `ρ = I/2`
(`r = 0`) and `Δ = (1/2) σ_z` (`v = (0,0,1)`), the true second-order limit of
`1 - F(ρ, ρ + ε Δ)` divided by `ε²` is `1/4 = (1/2) ∑ |Δ_{ij}|² / (λ_i + λ_j)`, whereas
the printed Eq. (6) prefactor `1/4` yields `1/8 ≠ 1/4` (off by a factor of `2`, besides
omitting `ε²` on the RHS). -/
public theorem erratum_e002_eq6_factor_two :
    Filter.Tendsto
      (fun ε : ℝ => qubitInfidelity ![0, 0, 0] (fun i => ![0, 0, 0] i + ε * ![0, 0, 1] i) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 4 : ℝ)) ∧
    (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ 2) / (1 / 2 + 1 / 2) + ((-1 / 2 : ℝ) ^ 2) / (1 / 2 + 1 / 2)) ≠
      (1 / 4 : ℝ) := by
  constructor
  · have hr : blochNormSq ![0, 0, 0] < 1 := by
      unfold blochNormSq blochDot; simp [Fin.sum_univ_three]
    have h := qubitInfidelity_second_order_exact hr ![0, 0, 1]
    have hval : (blochNormSq ![0, 0, 1] +
        (blochDot ![0, 0, 0] ![0, 0, 1]) ^ 2 / (1 - blochNormSq ![0, 0, 0])) / 4 = 1 / 4 := by
      unfold blochNormSq blochDot; simp [Fin.sum_univ_three]
    rwa [hval] at h
  · norm_num

/-! ### Section 2: Exact Binomial Sampling Moments and Static Pauli Lower Bound -/

/-- Exact binomial probability mass function `B(m, p)(k) = C(m, k) p^k (1 - p)^{m - k}`. -/
public def binomPMF (m : ℕ) (p : ℝ) (k : Fin (m + 1)) : ℝ :=
  (Nat.choose m k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (m - k.1)

/-- Nonnegativity of `binomPMF` for `p ∈ [0, 1]`. -/
public theorem binomPMF_nonneg (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin (m + 1)) :
    0 ≤ binomPMF m p k := by
  unfold binomPMF
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Normalization: `∑_{k=0}^m B(m, p)(k) = 1`. -/
public theorem binomPMF_sum_eq_one (m : ℕ) (p : ℝ) :
    ∑ k : Fin (m + 1), binomPMF m p k = 1 := by
  unfold binomPMF
  rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k))]
  have h := add_pow p (1 - p) m
  have h1 : (p + (1 - p)) ^ m = 1 := by simp
  rw [h1] at h
  conv_rhs => rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem binom_step_identity (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k) * f k =
      (1 - p) * ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * f k +
        p * ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * f (k + 1) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  have hsplit :
      ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) * f (k + 1) =
        ∑ k ∈ Finset.range (m + 1),
          ((Nat.choose m k : ℝ) * p ^ (k + 1) * (1 - p) ^ (m - k) * f (k + 1) +
           (Nat.choose m (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m - k) * f (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
    ring
  rw [hsplit, Finset.sum_add_distrib]
  have hterm1 :
      ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * p ^ (k + 1) * (1 - p) ^ (m - k) * f (k + 1) =
        p * ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * f (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring
  have hterm2 :
      (1 - p) ^ (m + 1) * f 0 +
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m - k) * f (k + 1) =
        (1 - p) * ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * f k := by
    rw [Finset.sum_range_succ (fun k =>
        (Nat.choose m (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m - k) * f (k + 1))]
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun k =>
        (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * f k)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    rw [mul_add, Finset.mul_sum]
    have h0 : (1 - p) * ((1 - p) ^ m * f 0) = (1 - p) ^ (m + 1) * f 0 := by
      rw [pow_succ]; ring
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < m := Finset.mem_range.mp hk
    have hpow : (1 - p) * (1 - p) ^ (m - (k + 1)) = (1 - p) ^ (m - k) := by
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
    linear_combination (Nat.choose m (k + 1) : ℝ) * p ^ (k + 1) * f (k + 1) * hpow.symm
  rw [hterm1]
  linarith [hterm2]

private theorem binom_central_moments_range (m : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) = 0) ∧
    (∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 2 =
          (m : ℝ) * p * (1 - p)) ∧
    (∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 3 =
          (m : ℝ) * p * (1 - p) * (1 - 2 * p)) ∧
    (∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 4 =
          (m : ℝ) * p * (1 - p) * (1 + 3 * ((m : ℝ) - 2) * p * (1 - p))) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rcases ih with ⟨ih1, ih2, ih3, ih4⟩
      have h0 : ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) = 1 := by
        have hb := binomPMF_sum_eq_one m p
        unfold binomPMF at hb
        rwa [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k))] at hb
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      -- Helper to expand a polynomial in (k - (m+1)*p) via d = k - m*p
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [binom_step_identity m p (fun k => (k : ℝ) - ((m + 1 : ℕ) : ℝ) * p)]
        have hL : ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) =
            -p := by
          have : ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) =
              (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p)) -
              p * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; rw [hcast]; ring
          rw [this, ih1, h0]; ring
        have hR : ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
              (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) = 1 - p := by
          have : ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
                (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) =
              (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p)) +
              (1 - p) * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
          rw [this, ih1, h0]; ring
        rw [hL, hR]; ring
      · rw [binom_step_identity m p (fun k => ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 2)]
        have hL : ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
              ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 2 =
            (m : ℝ) * p * (1 - p) + p ^ 2 := by
          have : ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
                ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 2 =
              (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 2) -
              2 * p * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p)) +
              p ^ 2 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; rw [hcast]; ring
          rw [this, ih2, ih1, h0]; ring
        have hR : ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
              (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 2 =
            (m : ℝ) * p * (1 - p) + (1 - p) ^ 2 := by
          have : ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
                (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 2 =
              (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 2) +
              2 * (1 - p) * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p)) +
              (1 - p) ^ 2 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
          rw [this, ih2, ih1, h0]; ring
        rw [hL, hR, hcast]; ring
      · rw [binom_step_identity m p (fun k => ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 3)]
        have hL : ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
              ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 3 =
            (m : ℝ) * p * (1 - p) * (1 - 2 * p) - 3 * p * ((m : ℝ) * p * (1 - p)) - p ^ 3 := by
          have : ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
                ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 3 =
              (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 3) -
              3 * p * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 2) +
              3 * p ^ 2 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p)) -
              p ^ 3 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; rw [hcast]; ring
          rw [this, ih3, ih2, ih1, h0]; ring
        have hR : ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
              (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 3 =
            (m : ℝ) * p * (1 - p) * (1 - 2 * p) + 3 * (1 - p) * ((m : ℝ) * p * (1 - p)) +
              (1 - p) ^ 3 := by
          have : ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
                (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 3 =
              (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 3) +
              3 * (1 - p) * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 2) +
              3 * (1 - p) ^ 2 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p)) +
              (1 - p) ^ 3 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
          rw [this, ih3, ih2, ih1, h0]; ring
        rw [hL, hR, hcast]; ring
      · rw [binom_step_identity m p (fun k => ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 4)]
        have hL : ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
              ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 4 =
            (m : ℝ) * p * (1 - p) * (1 + 3 * ((m : ℝ) - 2) * p * (1 - p)) -
              4 * p * ((m : ℝ) * p * (1 - p) * (1 - 2 * p)) +
              6 * p ^ 2 * ((m : ℝ) * p * (1 - p)) + p ^ 4 := by
          have : ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
                ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 4 =
              (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 4) -
              4 * p * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 3) +
              6 * p ^ 2 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 2) -
              4 * p ^ 3 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p)) +
              p ^ 4 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; rw [hcast]; ring
          rw [this, ih4, ih3, ih2, ih1, h0]; ring
        have hR : ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
              (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 4 =
            (m : ℝ) * p * (1 - p) * (1 + 3 * ((m : ℝ) - 2) * p * (1 - p)) +
              4 * (1 - p) * ((m : ℝ) * p * (1 - p) * (1 - 2 * p)) +
              6 * (1 - p) ^ 2 * ((m : ℝ) * p * (1 - p)) + (1 - p) ^ 4 := by
          have : ∑ k ∈ Finset.range (m + 1),
              (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) *
                (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * p) ^ 4 =
              (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 4) +
              4 * (1 - p) * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 3) +
              6 * (1 - p) ^ 2 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p) ^ 2) +
              4 * (1 - p) ^ 3 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - m * p)) +
              (1 - p) ^ 4 * (∑ k ∈ Finset.range (m + 1),
                (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
          rw [this, ih4, ih3, ih2, ih1, h0]; ring
        rw [hL, hR, hcast]; ring

/-- Empirical Pauli expectation value `r̂(k) = 2 k / m - 1` from `k` spin-up outcomes in `m` trials. -/
public def empPauli (m : ℕ) (k : Fin (m + 1)) : ℝ :=
  2 * (k.1 : ℝ) / (m : ℝ) - 1

/-- Unbiasedness of the empirical Pauli estimator: `𝔼[r̂] = r`. -/
public theorem empPauli_mean_sub_zero {m : ℕ} (hm : 0 < m) (r : ℝ) :
    ∑ k : Fin (m + 1), binomPMF m ((1 + r) / 2) k * (empPauli m k - r) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have h1 := (binom_central_moments_range m ((1 + r) / 2)).1
  have hconv : ∑ k : Fin (m + 1), binomPMF m ((1 + r) / 2) k * (empPauli m k - r) =
      (2 / (m : ℝ)) * ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * ((1 + r) / 2) ^ k * (1 - (1 + r) / 2) ^ (m - k) *
          ((k : ℝ) - (m : ℝ) * ((1 + r) / 2)) := by
    unfold binomPMF empPauli
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (Nat.choose m k : ℝ) * ((1 + r) / 2) ^ k * (1 - (1 + r) / 2) ^ (m - k) *
        (2 * (k : ℝ) / (m : ℝ) - 1 - r))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hmR]
    ring
  rw [hconv, h1, mul_zero]

/-- Exact variance of the empirical probability `k / m` (Eq. (4) with `m = N / 3`):
`𝔼[(k / m - p)²] = p (1 - p) / m`. -/
public theorem empProb_variance {m : ℕ} (hm : 0 < m) (p : ℝ) :
    ∑ k : Fin (m + 1), binomPMF m p k * ((k.1 : ℝ) / (m : ℝ) - p) ^ 2 =
      p * (1 - p) / (m : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have h2 := (binom_central_moments_range m p).2.1
  have hconv : ∑ k : Fin (m + 1), binomPMF m p k * ((k.1 : ℝ) / (m : ℝ) - p) ^ 2 =
      (1 / (m : ℝ) ^ 2) * ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) - (m : ℝ) * p) ^ 2 := by
    unfold binomPMF
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) * ((k : ℝ) / (m : ℝ) - p) ^ 2)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hmR]
  rw [hconv, h2]
  field_simp [hmR]

/-- Repaired Eq. (5): Exact variance of the empirical Pauli estimator `r̂ = 2 k / m - 1`
is `(1 - r²) / m` (for `m = N / 3`, this equals `3 (1 - r²) / N`, i.e., standard deviation
`√(3 / N) √(1 - r²)`). -/
public theorem empPauli_variance {m : ℕ} (hm : 0 < m) (r : ℝ) :
    ∑ k : Fin (m + 1), binomPMF m ((1 + r) / 2) k * (empPauli m k - r) ^ 2 =
      (1 - r ^ 2) / (m : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have h2 := empProb_variance hm ((1 + r) / 2)
  have hconv : ∑ k : Fin (m + 1), binomPMF m ((1 + r) / 2) k * (empPauli m k - r) ^ 2 =
      4 * ∑ k : Fin (m + 1), binomPMF m ((1 + r) / 2) k * ((k.1 : ℝ) / (m : ℝ) - (1 + r) / 2) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold empPauli
    ring
  rw [hconv, h2]
  ring

/-- Confirmed erratum `e001` (Eq. (5), PDF p. 2): for `N = 3 m` copies (`m` per Pauli axis)
at `r = ⟨σ_k⟩ = 0`, the exact variance of the Pauli expectation estimator is `3 / N`
(standard deviation `√(3 / N)`), whereas the printed Eq. (5) standard deviation `√(3 / (2 N))`
has variance `3 / (2 N) ≠ 3 / N` (spurious factor `1/2` inside the square root). -/
public theorem erratum_e001_eq5_pauli_variance {m : ℕ} (hm : 0 < m) :
    ∑ k : Fin (m + 1), binomPMF m ((1 + 0) / 2) k * (empPauli m k - 0) ^ 2 =
      3 / (3 * m : ℝ) ∧
    (Real.sqrt (3 / (2 * (3 * m : ℝ)))) ^ 2 ≠ 3 / (3 * m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  constructor
  · rw [empPauli_variance hm 0]
    field_simp [ne_of_gt hmR]
    ring
  · rw [Real.sq_sqrt (by positivity)]
    intro heq
    have h1 : (3 : ℝ) / (2 * (3 * (m : ℝ))) * (2 * (3 * (m : ℝ))) =
        (3 : ℝ) / (3 * (m : ℝ)) * (2 * (3 * (m : ℝ))) := by rw [heq]
    have h2 : (3 : ℝ) = 6 := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hmR
      field_simp [hm_ne] at h1
      linarith
    norm_num at h2

/-- Fourth central moment of the empirical Pauli estimator `r̂ = 2 k / m - 1`:
`𝔼[(r̂ - r)⁴] = (1 - r²) (4 + 3 (m - 2) (1 - r²)) / m³`. -/
public theorem empPauli_fourth_moment {m : ℕ} (hm : 0 < m) (r : ℝ) :
    ∑ k : Fin (m + 1), binomPMF m ((1 + r) / 2) k * (empPauli m k - r) ^ 4 =
      (1 - r ^ 2) * (4 + 3 * ((m : ℝ) - 2) * (1 - r ^ 2)) / (m : ℝ) ^ 3 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have h4 := (binom_central_moments_range m ((1 + r) / 2)).2.2.2
  have hconv : ∑ k : Fin (m + 1), binomPMF m ((1 + r) / 2) k * (empPauli m k - r) ^ 4 =
      (16 / (m : ℝ) ^ 4) * ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * ((1 + r) / 2) ^ k * (1 - (1 + r) / 2) ^ (m - k) *
          ((k : ℝ) - (m : ℝ) * ((1 + r) / 2)) ^ 4 := by
    unfold binomPMF empPauli
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (Nat.choose m k : ℝ) * ((1 + r) / 2) ^ k * (1 - (1 + r) / 2) ^ (m - k) *
        (2 * (k : ℝ) / (m : ℝ) - 1 - r) ^ 4)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hmR]
    ring
  rw [hconv, h4]
  field_simp [hmR]
  ring

/-- Joint probability mass of static Pauli measurements `(k_x, k_y, k_z)` with `m` copies per axis. -/
public def staticPauliPMF (m : ℕ) (r : BlochVec) (k : Fin 3 → Fin (m + 1)) : ℝ :=
  binomPMF m ((1 + r 0) / 2) (k 0) *
    binomPMF m ((1 + r 1) / 2) (k 1) *
    binomPMF m ((1 + r 2) / 2) (k 2)

/-- Linear-inversion Bloch estimate `r̂_lin(k)` from static Pauli counts `k`. -/
public def staticLinBloch (m : ℕ) (k : Fin 3 → Fin (m + 1)) : BlochVec :=
  fun i => empPauli m (k i)

/-- Radial projection of a Bloch vector onto the physical Bloch ball `{r | ‖r‖² ≤ 1}`. -/
public def projBlochBall (v : BlochVec) : BlochVec :=
  if blochNormSq v ≤ 1 then v
  else fun i => v i / Real.sqrt (blochNormSq v)

/-- The radial projection always yields a physical Bloch vector. -/
public theorem projBlochBall_isPhysical (v : BlochVec) :
    IsPhysicalBloch (projBlochBall v) := by
  unfold IsPhysicalBloch projBlochBall
  split_ifs with h
  · exact h
  · have hpos : 0 < blochNormSq v := by linarith
    have hsq : (Real.sqrt (blochNormSq v)) ^ 2 = blochNormSq v := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (blochNormSq v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = blochNormSq v := by
      unfold blochNormSq blochDot; simp [Fin.sum_univ_three]; ring
    have heq : blochNormSq (fun i => v i / Real.sqrt (blochNormSq v)) = 1 := by
      set d := blochNormSq v
      unfold blochNormSq blochDot
      simp only [Fin.sum_univ_three]
      rw [show v 0 / Real.sqrt d * (v 0 / Real.sqrt d) +
            v 1 / Real.sqrt d * (v 1 / Real.sqrt d) +
            v 2 / Real.sqrt d * (v 2 / Real.sqrt d) =
            (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (Real.sqrt d) ^ 2 by ring]
      rw [hsum, hsq, div_self (ne_of_gt hpos)]
    linarith [heq]

/-- Expected infidelity of static Pauli tomography (linear inversion followed by
physical Bloch-ball projection) using `N = 3 m` copies (`m` per axis). -/
public def expectedStaticInfidelity (m : ℕ) (r : BlochVec) : ℝ :=
  ∑ k : Fin 3 → Fin (m + 1),
    staticPauliPMF m r k * qubitInfidelity r (projBlochBall (staticLinBloch m k))

private theorem staticPauli_sum_split {m : ℕ} (f : (Fin 3 → Fin (m + 1)) → ℝ) :
    ∑ k : Fin 3 → Fin (m + 1), f k =
      ∑ k0 : Fin (m + 1), ∑ k1 : Fin (m + 1), ∑ k2 : Fin (m + 1), f ![k0, k1, k2] := by
  let e : (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) ≃ (Fin 3 → Fin (m + 1)) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun k => (k 0, k 1, k 2)
      left_inv := fun ⟨a, b, c⟩ => rfl
      right_inv := fun k => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]

private theorem staticPauliPMF_nonneg {m : ℕ} {r : BlochVec}
    (hr : IsPhysicalBloch r) (k : Fin 3 → Fin (m + 1)) :
    0 ≤ staticPauliPMF m r k := by
  unfold staticPauliPMF
  unfold IsPhysicalBloch at hr
  have hcomp : ∀ i : Fin 3, 0 ≤ (1 + r i) / 2 ∧ (1 + r i) / 2 ≤ 1 := by
    intro i
    have hsq : (r i) ^ 2 ≤ 1 := by
      have hi : r i * r i ≤ blochNormSq r := by
        unfold blochNormSq blochDot
        exact Finset.single_le_sum (fun j _ => mul_self_nonneg (r j)) (Finset.mem_univ i)
      nlinarith [hr, hi]
    constructor <;> nlinarith [sq_nonneg (r i + 1), sq_nonneg (r i - 1)]
  exact mul_nonneg
    (mul_nonneg (binomPMF_nonneg m (hcomp 0).1 (hcomp 0).2 _)
      (binomPMF_nonneg m (hcomp 1).1 (hcomp 1).2 _))
    (binomPMF_nonneg m (hcomp 2).1 (hcomp 2).2 _)

private theorem sum_prod3 {α : Type*} [Fintype α] (f g h : α → ℝ) :
    ∑ a : α, ∑ b : α, ∑ c : α, f a * g b * h c =
      (∑ a : α, f a) * (∑ b : α, g b) * (∑ c : α, h c) := by
  calc ∑ a : α, ∑ b : α, ∑ c : α, f a * g b * h c
      = ∑ a : α, ∑ b : α, (f a * g b) * ∑ c : α, h c := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ a : α, (∑ b : α, f a * g b) * ∑ c : α, h c := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul]
    _ = (∑ a : α, f a * ∑ b : α, g b) * ∑ c : α, h c := by
        rw [← Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ a : α, f a) * (∑ b : α, g b) * (∑ c : α, h c) := by
        rw [← Finset.sum_mul]

/-- Exact expected squared Euclidean error of static Pauli linear inversion:
`𝔼[‖r̂_lin - r‖²] = (3 - ‖r‖²) / m`. -/
public theorem staticPauli_expected_normSq_error {m : ℕ} (hm : 0 < m) (r : BlochVec) :
    ∑ k : Fin 3 → Fin (m + 1),
      staticPauliPMF m r k * blochNormSq (fun i => staticLinBloch m k i - r i) =
      (3 - blochNormSq r) / (m : ℝ) := by
  rw [staticPauli_sum_split]
  have hsum : ∀ i : Fin 3, ∑ k : Fin (m + 1), binomPMF m ((1 + r i) / 2) k = 1 :=
    fun i => binomPMF_sum_eq_one m ((1 + r i) / 2)
  have hvar : ∀ i : Fin 3,
      ∑ k : Fin (m + 1), binomPMF m ((1 + r i) / 2) k * (empPauli m k - r i) ^ 2 =
        (1 - r i ^ 2) / (m : ℝ) :=
    fun i => empPauli_variance hm (r i)
  have hterm : ∀ k0 k1 k2 : Fin (m + 1),
      staticPauliPMF m r ![k0, k1, k2] *
          blochNormSq (fun i => staticLinBloch m ![k0, k1, k2] i - r i) =
        (binomPMF m ((1 + r 0) / 2) k0 * (empPauli m k0 - r 0) ^ 2) *
            binomPMF m ((1 + r 1) / 2) k1 * binomPMF m ((1 + r 2) / 2) k2 +
        binomPMF m ((1 + r 0) / 2) k0 *
            (binomPMF m ((1 + r 1) / 2) k1 * (empPauli m k1 - r 1) ^ 2) *
            binomPMF m ((1 + r 2) / 2) k2 +
        binomPMF m ((1 + r 0) / 2) k0 * binomPMF m ((1 + r 1) / 2) k1 *
            (binomPMF m ((1 + r 2) / 2) k2 * (empPauli m k2 - r 2) ^ 2) := by
    intro k0 k1 k2
    unfold staticPauliPMF blochNormSq blochDot staticLinBloch
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, sum_prod3, hsum, hvar]
  unfold blochNormSq blochDot
  simp only [Fin.sum_univ_three]
  ring

private theorem lyapunov_l1_lower {α : Type*} [Fintype α]
    (w Z : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, w a * (Z a) ^ 2) ^ 3 ≤
      (∑ a, w a * |Z a|) ^ 2 * (∑ a, w a * (Z a) ^ 4) := by
  have h1 : (∑ a, w a * (Z a) ^ 2) ^ 2 ≤
      (∑ a, w a * |Z a|) * (∑ a, w a * |Z a| ^ 3) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
      (fun a => Real.sqrt (w a * |Z a|)) (fun a => Real.sqrt (w a * |Z a| ^ 3))
    have hlhs : ∑ a, Real.sqrt (w a * |Z a|) * Real.sqrt (w a * |Z a| ^ 3) =
        ∑ a, w a * (Z a) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hwa : 0 ≤ w a := hw a
      have habs : 0 ≤ |Z a| := abs_nonneg (Z a)
      rw [← Real.sqrt_mul (mul_nonneg hwa habs)]
      have hmul : w a * |Z a| * (w a * |Z a| ^ 3) = (w a * (Z a) ^ 2) ^ 2 := by
        have hsq : |Z a| ^ 2 = (Z a) ^ 2 := sq_abs (Z a)
        calc w a * |Z a| * (w a * |Z a| ^ 3) = (w a) ^ 2 * (|Z a| ^ 2) ^ 2 := by ring
          _ = (w a) ^ 2 * ((Z a) ^ 2) ^ 2 := by rw [hsq]
          _ = (w a * (Z a) ^ 2) ^ 2 := by ring
      rw [hmul, Real.sqrt_sq (mul_nonneg hwa (sq_nonneg (Z a)))]
    have hrhs1 : ∑ a, Real.sqrt (w a * |Z a|) ^ 2 = ∑ a, w a * |Z a| :=
      Finset.sum_congr rfl fun a _ => Real.sq_sqrt (mul_nonneg (hw a) (abs_nonneg _))
    have hrhs2 : ∑ a, Real.sqrt (w a * |Z a| ^ 3) ^ 2 = ∑ a, w a * |Z a| ^ 3 :=
      Finset.sum_congr rfl fun a _ =>
        Real.sq_sqrt (mul_nonneg (hw a) (pow_nonneg (abs_nonneg _) 3))
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs
  have h2 : (∑ a, w a * |Z a| ^ 3) ^ 2 ≤
      (∑ a, w a * (Z a) ^ 2) * (∑ a, w a * (Z a) ^ 4) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
      (fun a => Real.sqrt (w a) * |Z a|) (fun a => Real.sqrt (w a) * (Z a) ^ 2)
    have hlhs : ∑ a, (Real.sqrt (w a) * |Z a|) * (Real.sqrt (w a) * (Z a) ^ 2) =
        ∑ a, w a * |Z a| ^ 3 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : (Real.sqrt (w a)) ^ 2 = w a := Real.sq_sqrt (hw a)
      have habs : |Z a| ^ 2 = (Z a) ^ 2 := sq_abs (Z a)
      calc (Real.sqrt (w a) * |Z a|) * (Real.sqrt (w a) * (Z a) ^ 2)
          = (Real.sqrt (w a)) ^ 2 * |Z a| * (Z a) ^ 2 := by ring
        _ = w a * |Z a| * |Z a| ^ 2 := by rw [hsq, ← habs]
        _ = w a * |Z a| ^ 3 := by ring
    have hrhs1 : ∑ a, (Real.sqrt (w a) * |Z a|) ^ 2 = ∑ a, w a * (Z a) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : (Real.sqrt (w a)) ^ 2 = w a := Real.sq_sqrt (hw a)
      have habs : |Z a| ^ 2 = (Z a) ^ 2 := sq_abs (Z a)
      calc (Real.sqrt (w a) * |Z a|) ^ 2 = (Real.sqrt (w a)) ^ 2 * |Z a| ^ 2 := by ring
        _ = w a * (Z a) ^ 2 := by rw [hsq, habs]
    have hrhs2 : ∑ a, (Real.sqrt (w a) * (Z a) ^ 2) ^ 2 = ∑ a, w a * (Z a) ^ 4 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : (Real.sqrt (w a)) ^ 2 = w a := Real.sq_sqrt (hw a)
      calc (Real.sqrt (w a) * (Z a) ^ 2) ^ 2 = (Real.sqrt (w a)) ^ 2 * (Z a) ^ 4 := by ring
        _ = w a * (Z a) ^ 4 := by rw [hsq]
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs
  have hS2 : 0 ≤ ∑ a, w a * (Z a) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  have hS1 : 0 ≤ ∑ a, w a * |Z a| :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (abs_nonneg _)
  have hS3 : 0 ≤ ∑ a, w a * |Z a| ^ 3 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (pow_nonneg (abs_nonneg _) 3)
  by_cases hS20 : ∑ a, w a * (Z a) ^ 2 = 0
  · rw [hS20, zero_pow (by norm_num)]
    have hS4 : 0 ≤ ∑ a, w a * (Z a) ^ 4 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (by positivity)
    exact mul_nonneg (sq_nonneg _) hS4
  · have hS2pos : 0 < ∑ a, w a * (Z a) ^ 2 := lt_of_le_of_ne hS2 (Ne.symm hS20)
    have hpow4 : (∑ a, w a * (Z a) ^ 2) ^ 4 ≤
        (∑ a, w a * |Z a|) ^ 2 * (∑ a, w a * |Z a| ^ 3) ^ 2 := by
      nlinarith [sq_nonneg ((∑ a, w a * (Z a) ^ 2) ^ 2), h1, mul_nonneg hS1 hS3]
    have hstep : (∑ a, w a * |Z a|) ^ 2 * (∑ a, w a * |Z a| ^ 3) ^ 2 ≤
        (∑ a, w a * |Z a|) ^ 2 * ((∑ a, w a * (Z a) ^ 2) * (∑ a, w a * (Z a) ^ 4)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    nlinarith [hpow4, hstep]

/-- The off-axis pure state `r_diag = (1/√3, 1/√3, 1/√3)` used to witness the
worst-case `Ω(1/√N)` static tomography lower bound. -/
public def diagPureBloch : BlochVec :=
  ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]

/-- `diagPureBloch` is a pure Bloch vector (`‖r_diag‖² = 1`). -/
public theorem diagPureBloch_isPure : IsPureBloch diagPureBloch := by
  unfold IsPureBloch blochNormSq blochDot diagPureBloch
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hne]
  nlinarith [h3]

/-- Finite-sample worst-case `Ω(1/√N)` lower bound for static Pauli tomography
(Sec. "Adaptive Tomography", PDF p. 2): for `diagPureBloch = (1/√3, 1/√3, 1/√3)` and
every `m ≥ 400` (`N = 3 m` total copies),
`𝔼[1 - F(ρ(r_diag), ρ(projBlochBall(r̂_lin)))] ≥ 1 / (30 √(3 m))`. -/
public theorem staticPauli_worstCase_infidelity_lower_bound {m : ℕ} (hm : 400 ≤ m) :
    1 / (30 * Real.sqrt (3 * (m : ℝ))) ≤ expectedStaticInfidelity m diagPureBloch := by
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm400 : (400 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr_pure : IsPureBloch diagPureBloch := diagPureBloch_isPure
  have hr_phys : IsPhysicalBloch diagPureBloch := le_of_eq hr_pure
  let Z : (Fin 3 → Fin (m + 1)) → ℝ :=
    fun k => blochDot diagPureBloch (staticLinBloch m k) - 1
  have hZ_eq : ∀ k, Z k =
      (1 / Real.sqrt 3) * ((empPauli m (k 0) - 1 / Real.sqrt 3) +
        (empPauli m (k 1) - 1 / Real.sqrt 3) + (empPauli m (k 2) - 1 / Real.sqrt 3)) := by
    intro k
    dsimp only [Z]
    unfold blochDot diagPureBloch staticLinBloch
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [h3]
  -- Pointwise lower bound: 1 - F(r, proj(v)) ≥ (1/2) * (max 0 (-Z) - Z²)
  have hpoint : ∀ k,
      (1 / 2 : ℝ) * (max 0 (-Z k) - (Z k) ^ 2) ≤
        qubitInfidelity diagPureBloch (projBlochBall (staticLinBloch m k)) := by
    intro k
    rw [qubitInfidelity_pure_exact hr_pure]
    have hmin : min 1 (max 0 (-Z k)) ≤ 1 - blochDot diagPureBloch (projBlochBall (staticLinBloch m k)) := by
      unfold projBlochBall
      split_ifs with hball
      · have h1m : 1 - blochDot diagPureBloch (staticLinBloch m k) = -Z k := by
          dsimp only [Z]; ring
        rw [h1m]
        by_cases hneg : 0 ≤ -Z k
        · exact le_trans (min_le_right _ _) (by rw [max_eq_right hneg])
        · have hmax0 : max 0 (-Z k) = 0 := max_eq_left (le_of_not_ge hneg)
          rw [hmax0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
          have hcs := blochDot_sq_le diagPureBloch (staticLinBloch m k)
          rw [hr_pure, one_mul] at hcs
          have hle1 : blochDot diagPureBloch (staticLinBloch m k) ≤ 1 := by
            nlinarith [sq_nonneg (blochDot diagPureBloch (staticLinBloch m k) - 1)]
          linarith [h1m]
      · have hnorm_gt : 1 < blochNormSq (staticLinBloch m k) := lt_of_not_ge hball
        have hsqrt_gt : 1 < Real.sqrt (blochNormSq (staticLinBloch m k)) := by
          rw [Real.lt_sqrt (by norm_num)]; linarith [hnorm_gt]
        have hdot_scale :
            blochDot diagPureBloch
                (fun i => staticLinBloch m k i / Real.sqrt (blochNormSq (staticLinBloch m k))) =
              (1 + Z k) / Real.sqrt (blochNormSq (staticLinBloch m k)) := by
          dsimp only [Z]
          unfold blochDot
          simp only [Fin.sum_univ_three]
          ring
        rw [hdot_scale]
        by_cases h1Z : 0 ≤ 1 + Z k
        · have hdiv : (1 + Z k) / Real.sqrt (blochNormSq (staticLinBloch m k)) ≤ 1 + Z k :=
            div_le_self h1Z (le_of_lt hsqrt_gt)
          have hge : -Z k ≤ 1 - (1 + Z k) / Real.sqrt (blochNormSq (staticLinBloch m k)) := by
            linarith
          by_cases hneg : 0 ≤ -Z k
          · exact le_trans (min_le_right _ _) (by rw [max_eq_right hneg]; exact hge)
          · have hmax0 : max 0 (-Z k) = 0 := max_eq_left (le_of_not_ge hneg)
            rw [hmax0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
            have hcs := blochDot_sq_le diagPureBloch
              (fun i => staticLinBloch m k i / Real.sqrt (blochNormSq (staticLinBloch m k)))
            have hproj_norm : blochNormSq
                (fun i => staticLinBloch m k i / Real.sqrt (blochNormSq (staticLinBloch m k))) = 1 := by
              have hne : Real.sqrt (blochNormSq (staticLinBloch m k)) ≠ 0 := by linarith
              have hsq : (Real.sqrt (blochNormSq (staticLinBloch m k))) ^ 2 =
                  blochNormSq (staticLinBloch m k) := Real.sq_sqrt (by linarith)
              have hsum : staticLinBloch m k 0 ^ 2 + staticLinBloch m k 1 ^ 2 +
                  staticLinBloch m k 2 ^ 2 = blochNormSq (staticLinBloch m k) := by
                unfold blochNormSq blochDot; simp [Fin.sum_univ_three]; ring
              set d := blochNormSq (staticLinBloch m k)
              unfold blochNormSq blochDot
              simp only [Fin.sum_univ_three]
              rw [show staticLinBloch m k 0 / Real.sqrt d *
                    (staticLinBloch m k 0 / Real.sqrt d) +
                  staticLinBloch m k 1 / Real.sqrt d *
                    (staticLinBloch m k 1 / Real.sqrt d) +
                  staticLinBloch m k 2 / Real.sqrt d *
                    (staticLinBloch m k 2 / Real.sqrt d) =
                  (staticLinBloch m k 0 ^ 2 + staticLinBloch m k 1 ^ 2 +
                    staticLinBloch m k 2 ^ 2) / (Real.sqrt d) ^ 2 by ring]
              rw [hsum, hsq, div_self (by linarith)]
            rw [hr_pure, hproj_norm, one_mul, hdot_scale] at hcs
            nlinarith [sq_nonneg ((1 + Z k) / Real.sqrt (blochNormSq (staticLinBloch m k)) - 1)]
        · have hdiv_neg : (1 + Z k) / Real.sqrt (blochNormSq (staticLinBloch m k)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1Z) (by linarith)
          exact le_trans (min_le_left _ _) (by linarith)
    have haux : max 0 (-Z k) - (Z k) ^ 2 ≤ min 1 (max 0 (-Z k)) := by
      rcases le_total 0 (-Z k) with hneg | hpos
      · rw [max_eq_right hneg]
        rcases le_total 1 (-Z k) with hge1 | hle1
        · rw [min_eq_left hge1]
          nlinarith [sq_nonneg (-Z k - 1)]
        · rw [min_eq_right hle1]
          nlinarith [sq_nonneg (Z k)]
      · rw [max_eq_left hpos, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        nlinarith [sq_nonneg (Z k)]
    linarith
  let r0 : ℝ := 1 / Real.sqrt 3
  have hr0_sq : 1 - r0 ^ 2 = 2 / 3 := by
    dsimp only [r0]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [h3]
  have hsum1 : ∑ k : Fin (m + 1), binomPMF m ((1 + r0) / 2) k = 1 :=
    binomPMF_sum_eq_one m ((1 + r0) / 2)
  have hm1 : ∑ k : Fin (m + 1), binomPMF m ((1 + r0) / 2) k * (empPauli m k - r0) = 0 :=
    empPauli_mean_sub_zero hm_pos r0
  have hm2 : ∑ k : Fin (m + 1), binomPMF m ((1 + r0) / 2) k * (empPauli m k - r0) ^ 2 =
      2 / (3 * (m : ℝ)) := by
    rw [empPauli_variance hm_pos r0, hr0_sq]; ring
  have hm4 : ∑ k : Fin (m + 1), binomPMF m ((1 + r0) / 2) k * (empPauli m k - r0) ^ 4 =
      (2 / 3) * (4 + 2 * ((m : ℝ) - 2)) / (m : ℝ) ^ 3 := by
    rw [empPauli_fourth_moment hm_pos r0, hr0_sq]; ring
  have hEZ : ∑ k : Fin 3 → Fin (m + 1), staticPauliPMF m diagPureBloch k * Z k = 0 := by
    rw [staticPauli_sum_split]
    have hterm : ∀ k0 k1 k2,
        staticPauliPMF m diagPureBloch ![k0, k1, k2] * Z ![k0, k1, k2] =
          r0 * ((binomPMF m ((1 + r0) / 2) k0 * (empPauli m k0 - r0)) *
                  binomPMF m ((1 + r0) / 2) k1 * binomPMF m ((1 + r0) / 2) k2 +
                binomPMF m ((1 + r0) / 2) k0 *
                  (binomPMF m ((1 + r0) / 2) k1 * (empPauli m k1 - r0)) *
                  binomPMF m ((1 + r0) / 2) k2 +
                binomPMF m ((1 + r0) / 2) k0 * binomPMF m ((1 + r0) / 2) k1 *
                  (binomPMF m ((1 + r0) / 2) k2 * (empPauli m k2 - r0))) := by
      intro k0 k1 k2
      rw [hZ_eq]
      unfold staticPauliPMF diagPureBloch
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      dsimp only [r0]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, sum_prod3, hsum1, hm1]
    ring
  have hEZ2 : ∑ k : Fin 3 → Fin (m + 1), staticPauliPMF m diagPureBloch k * (Z k) ^ 2 =
      2 / (3 * (m : ℝ)) := by
    rw [staticPauli_sum_split]
    have hterm : ∀ k0 k1 k2,
        staticPauliPMF m diagPureBloch ![k0, k1, k2] * (Z ![k0, k1, k2]) ^ 2 =
          (1 / 3 : ℝ) *
            ((binomPMF m ((1 + r0) / 2) k0 * (empPauli m k0 - r0) ^ 2) *
                binomPMF m ((1 + r0) / 2) k1 * binomPMF m ((1 + r0) / 2) k2 +
             binomPMF m ((1 + r0) / 2) k0 *
                (binomPMF m ((1 + r0) / 2) k1 * (empPauli m k1 - r0) ^ 2) *
                binomPMF m ((1 + r0) / 2) k2 +
             binomPMF m ((1 + r0) / 2) k0 * binomPMF m ((1 + r0) / 2) k1 *
                (binomPMF m ((1 + r0) / 2) k2 * (empPauli m k2 - r0) ^ 2) +
             (2 * (binomPMF m ((1 + r0) / 2) k0 * (empPauli m k0 - r0))) *
                (binomPMF m ((1 + r0) / 2) k1 * (empPauli m k1 - r0)) *
                binomPMF m ((1 + r0) / 2) k2 +
             (2 * (binomPMF m ((1 + r0) / 2) k0 * (empPauli m k0 - r0))) *
                binomPMF m ((1 + r0) / 2) k1 *
                (binomPMF m ((1 + r0) / 2) k2 * (empPauli m k2 - r0)) +
             (2 * binomPMF m ((1 + r0) / 2) k0) *
                (binomPMF m ((1 + r0) / 2) k1 * (empPauli m k1 - r0)) *
                (binomPMF m ((1 + r0) / 2) k2 * (empPauli m k2 - r0))) := by
      intro k0 k1 k2
      rw [hZ_eq]
      unfold staticPauliPMF diagPureBloch
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have h3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      dsimp only [r0]
      linear_combination (binomPMF m ((1 + 1 / Real.sqrt 3) / 2) k0 *
        binomPMF m ((1 + 1 / Real.sqrt 3) / 2) k1 *
        binomPMF m ((1 + 1 / Real.sqrt 3) / 2) k2 *
        (empPauli m k0 - 1 / Real.sqrt 3 + (empPauli m k1 - 1 / Real.sqrt 3) +
          (empPauli m k2 - 1 / Real.sqrt 3)) ^ 2) * h3
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, sum_prod3, ← Finset.mul_sum,
      hsum1, hm1, hm2]
    ring
  have hEZ4 : ∑ k : Fin 3 → Fin (m + 1), staticPauliPMF m diagPureBloch k * (Z k) ^ 4 ≤
      12 / (m : ℝ) ^ 2 := by
    have hpow4_le : ∀ k, (Z k) ^ 4 ≤
        3 * ((empPauli m (k 0) - r0) ^ 4 + (empPauli m (k 1) - r0) ^ 4 +
          (empPauli m (k 2) - r0) ^ 4) := by
      intro k
      rw [hZ_eq]
      have h9 : (1 / Real.sqrt 3) ^ 4 = 1 / 9 := by
        have h3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        calc (1 / Real.sqrt 3) ^ 4 = ((1 / Real.sqrt 3) ^ 2) ^ 2 := by ring
          _ = (1 / 3) ^ 2 := by rw [h3]
          _ = 1 / 9 := by norm_num
      have hconv4 : ∀ a b c : ℝ, (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
        intro a b c
        have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
          nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]
        nlinarith [sq_nonneg (a + b + c), sq_nonneg (a ^ 2 + b ^ 2 + c ^ 2)]
      dsimp only [r0]
      have hmul : ((1 / Real.sqrt 3) * ((empPauli m (k 0) - 1 / Real.sqrt 3) +
          (empPauli m (k 1) - 1 / Real.sqrt 3) + (empPauli m (k 2) - 1 / Real.sqrt 3))) ^ 4 =
          (1 / 9 : ℝ) * ((empPauli m (k 0) - 1 / Real.sqrt 3) +
            (empPauli m (k 1) - 1 / Real.sqrt 3) + (empPauli m (k 2) - 1 / Real.sqrt 3)) ^ 4 := by
        rw [mul_pow, h9]
      rw [hmul]
      linarith [hconv4 (empPauli m (k 0) - 1 / Real.sqrt 3)
        (empPauli m (k 1) - 1 / Real.sqrt 3) (empPauli m (k 2) - 1 / Real.sqrt 3)]
    calc ∑ k : Fin 3 → Fin (m + 1), staticPauliPMF m diagPureBloch k * (Z k) ^ 4
        ≤ ∑ k : Fin 3 → Fin (m + 1), staticPauliPMF m diagPureBloch k *
            (3 * ((empPauli m (k 0) - r0) ^ 4 + (empPauli m (k 1) - r0) ^ 4 +
              (empPauli m (k 2) - r0) ^ 4)) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpow4_le k) (staticPauliPMF_nonneg hr_phys k)
      _ = 3 * (3 * ((2 / 3) * (4 + 2 * ((m : ℝ) - 2)) / (m : ℝ) ^ 3)) := by
          rw [staticPauli_sum_split]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have hterm : ∀ k0 k1 k2,
              staticPauliPMF m diagPureBloch ![k0, k1, k2] *
                  (3 * ((empPauli m k0 - r0) ^ 4 + (empPauli m k1 - r0) ^ 4 +
                    (empPauli m k2 - r0) ^ 4)) =
                3 * ((binomPMF m ((1 + r0) / 2) k0 * (empPauli m k0 - r0) ^ 4) *
                      binomPMF m ((1 + r0) / 2) k1 * binomPMF m ((1 + r0) / 2) k2 +
                    binomPMF m ((1 + r0) / 2) k0 *
                      (binomPMF m ((1 + r0) / 2) k1 * (empPauli m k1 - r0) ^ 4) *
                      binomPMF m ((1 + r0) / 2) k2 +
                    binomPMF m ((1 + r0) / 2) k0 * binomPMF m ((1 + r0) / 2) k1 *
                      (binomPMF m ((1 + r0) / 2) k2 * (empPauli m k2 - r0) ^ 4)) := by
            intro k0 k1 k2
            unfold staticPauliPMF diagPureBloch
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            dsimp only [r0]; ring
          simp_rw [hterm]
          simp_rw [← Finset.mul_sum]
          simp_rw [Finset.sum_add_distrib, sum_prod3, hsum1, hm4]
          ring
      _ = 12 / (m : ℝ) ^ 2 := by
          have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hmR
          field_simp [hm_ne]; ring
  -- Lyapunov bound: E[|Z|] ≥ 7 / (45 √m)
  let Eabs := ∑ k : Fin 3 → Fin (m + 1), staticPauliPMF m diagPureBloch k * |Z k|
  have hEabs_nonneg : 0 ≤ Eabs :=
    Finset.sum_nonneg fun k _ => mul_nonneg (staticPauliPMF_nonneg hr_phys k) (abs_nonneg _)
  have hlyap := lyapunov_l1_lower (staticPauliPMF m diagPureBloch) Z
    (staticPauliPMF_nonneg hr_phys)
  have hEabs_sq : 2 / (81 * (m : ℝ)) ≤ Eabs ^ 2 := by
    have h1 : (2 / (3 * (m : ℝ))) ^ 3 ≤ Eabs ^ 2 * (12 / (m : ℝ) ^ 2) := by
      calc (2 / (3 * (m : ℝ))) ^ 3
          = (∑ k, staticPauliPMF m diagPureBloch k * (Z k) ^ 2) ^ 3 := by rw [hEZ2]
        _ ≤ Eabs ^ 2 * (∑ k, staticPauliPMF m diagPureBloch k * (Z k) ^ 4) := hlyap
        _ ≤ Eabs ^ 2 * (12 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hEZ4 (sq_nonneg _)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hmR
    have hm_pos3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    have hmul : 8 / (27 * (m : ℝ) ^ 3) ≤ Eabs ^ 2 * (12 / (m : ℝ) ^ 2) := by
      have : (2 / (3 * (m : ℝ))) ^ 3 = 8 / (27 * (m : ℝ) ^ 3) := by ring
      rwa [← this]
    have hdiv : (8 / (27 * (m : ℝ) ^ 3)) / (12 / (m : ℝ) ^ 2) ≤ Eabs ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact hmul
    have hsimp : (8 / (27 * (m : ℝ) ^ 3)) / (12 / (m : ℝ) ^ 2) = 2 / (81 * (m : ℝ)) := by
      field_simp [hm_ne]; ring
    rwa [hsimp] at hdiv
  have hEabs_ge : 7 / (45 * Real.sqrt (m : ℝ)) ≤ Eabs := by
    have hsq_lt : (7 / (45 * Real.sqrt (m : ℝ))) ^ 2 ≤ 2 / (81 * (m : ℝ)) := by
      have hsm : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmR)
      have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmR)
      rw [div_pow, mul_pow, hsm]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hmR]
    have hsq_le : (7 / (45 * Real.sqrt (m : ℝ))) ^ 2 ≤ Eabs ^ 2 := le_trans hsq_lt hEabs_sq
    nlinarith [hEabs_nonneg, show (0 : ℝ) ≤ 7 / (45 * Real.sqrt (m : ℝ)) by positivity]
  -- Since E[Z] = 0, E[max 0 (-Z)] = (1/2) E[|Z|]
  have hEneg : ∑ k : Fin 3 → Fin (m + 1), staticPauliPMF m diagPureBloch k * max 0 (-Z k) =
      Eabs / 2 := by
    have h2 : ∀ x : ℝ, 2 * max 0 (-x) = |x| - x := by
      intro x
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right (by linarith), abs_of_nonpos hx]; ring
      · rw [max_eq_left (by linarith), abs_of_nonneg hx]; ring
    have hsum2 :
        2 * ∑ k : Fin 3 → Fin (m + 1), staticPauliPMF m diagPureBloch k * max 0 (-Z k) =
          Eabs - ∑ k : Fin 3 → Fin (m + 1), staticPauliPMF m diagPureBloch k * Z k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := h2 (Z k)
      linear_combination staticPauliPMF m diagPureBloch k * this
    rw [hEZ, sub_zero] at hsum2
    linarith
  -- Combine lower bound and conclude
  have hExp_ge : (1 / 2 : ℝ) * (Eabs / 2 - 2 / (3 * (m : ℝ))) ≤
      expectedStaticInfidelity m diagPureBloch := by
    unfold expectedStaticInfidelity
    calc (1 / 2 : ℝ) * (Eabs / 2 - 2 / (3 * (m : ℝ)))
        = ∑ k : Fin 3 → Fin (m + 1),
            staticPauliPMF m diagPureBloch k * ((1 / 2 : ℝ) * (max 0 (-Z k) - (Z k) ^ 2)) := by
          have hsplit : ∑ k : Fin 3 → Fin (m + 1),
              staticPauliPMF m diagPureBloch k * ((1 / 2 : ℝ) * (max 0 (-Z k) - (Z k) ^ 2)) =
              (1 / 2 : ℝ) *
                ((∑ k, staticPauliPMF m diagPureBloch k * max 0 (-Z k)) -
                 (∑ k, staticPauliPMF m diagPureBloch k * (Z k) ^ 2)) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hsplit, hEneg, hEZ2]
      _ ≤ ∑ k : Fin 3 → Fin (m + 1),
            staticPauliPMF m diagPureBloch k *
              qubitInfidelity diagPureBloch (projBlochBall (staticLinBloch m k)) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpoint k) (staticPauliPMF_nonneg hr_phys k)
  have hsm_ge20 : (20 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hmR)]
    linarith [hm400]
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hZ2_le : 2 / (3 * (m : ℝ)) ≤ 1 / (30 * Real.sqrt (m : ℝ)) := by
    have hsm_sq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmR)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsm_ge20, hsm_pos, hsm_sq]
  have hmid : 1 / (45 * Real.sqrt (m : ℝ)) ≤ (1 / 2 : ℝ) * (Eabs / 2 - 2 / (3 * (m : ℝ))) := by
    have h1 : 7 / (90 * Real.sqrt (m : ℝ)) ≤ Eabs / 2 := by
      have : 7 / (90 * Real.sqrt (m : ℝ)) = (7 / (45 * Real.sqrt (m : ℝ))) / 2 := by ring
      rw [this]; linarith
    have h2 : 1 / (45 * Real.sqrt (m : ℝ)) =
        (1 / 2 : ℝ) * (7 / (90 * Real.sqrt (m : ℝ)) - 1 / (30 * Real.sqrt (m : ℝ))) := by ring
    rw [h2]
    linarith
  have hfinal : 1 / (30 * Real.sqrt (3 * (m : ℝ))) ≤ 1 / (45 * Real.sqrt (m : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hs3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith [hs3, hsm_pos]
  exact le_trans hfinal (le_trans hmid hExp_ge)

/-- Aligned-axis exception (Fig. 1(b), PDF p. 2): when the true pure state is aligned with
a measured Pauli axis (`r = (0, 0, 1)`), static Pauli tomography achieves `O(1/N)`
expected infidelity (`≤ 1 / (2 m) = 3 / (2 N)` for `N = 3 m` copies). -/
public theorem staticPauli_aligned_pure_rate {m : ℕ} (hm : 0 < m) :
    expectedStaticInfidelity m ![0, 0, 1] ≤ 1 / (2 * (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pure : IsPureBloch ![0, 0, 1] := by
    unfold IsPureBloch blochNormSq blochDot; simp [Fin.sum_univ_three]
  have hr_phys : IsPhysicalBloch ![0, 0, 1] := le_of_eq hr_pure
  -- When r = (0, 0, 1), binomPMF m 1 k₂ = 0 unless k₂ = m (where empPauli m k₂ = 1)
  have hpoint : ∀ k : Fin 3 → Fin (m + 1),
      staticPauliPMF m ![0, 0, 1] k *
          qubitInfidelity ![0, 0, 1] (projBlochBall (staticLinBloch m k)) ≤
        staticPauliPMF m ![0, 0, 1] k *
          ((empPauli m (k 0) ^ 2 + empPauli m (k 1) ^ 2) / 4) := by
    intro k
    by_cases hk2 : k 2 = ⟨m, Nat.lt_succ_self m⟩
    · have hemp2 : staticLinBloch m k 2 = 1 := by
        unfold staticLinBloch empPauli
        rw [hk2]
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hmR
        field_simp [hm_ne]; ring
      have hnorm : blochNormSq (staticLinBloch m k) =
          1 + (empPauli m (k 0) ^ 2 + empPauli m (k 1) ^ 2) := by
        unfold blochNormSq blochDot staticLinBloch
        simp only [Fin.sum_univ_three]
        have h2 : empPauli m (k 2) = 1 := hemp2
        rw [h2]; ring
      have hge1 : 1 ≤ blochNormSq (staticLinBloch m k) := by
        rw [hnorm]; nlinarith [sq_nonneg (empPauli m (k 0)), sq_nonneg (empPauli m (k 1))]
      have hinf_le : qubitInfidelity ![0, 0, 1] (projBlochBall (staticLinBloch m k)) ≤
          (empPauli m (k 0) ^ 2 + empPauli m (k 1) ^ 2) / 4 := by
        rw [qubitInfidelity_pure_exact hr_pure]
        unfold projBlochBall
        split_ifs with hball
        · have heq1 : blochNormSq (staticLinBloch m k) = 1 := le_antisymm hball hge1
          have hdot : blochDot ![0, 0, 1] (staticLinBloch m k) = 1 := by
            unfold blochDot; simp [Fin.sum_univ_three, hemp2]
          rw [hdot]
          nlinarith [sq_nonneg (empPauli m (k 0)), sq_nonneg (empPauli m (k 1))]
        · have hdot : blochDot ![0, 0, 1]
              (fun i => staticLinBloch m k i / Real.sqrt (blochNormSq (staticLinBloch m k))) =
              1 / Real.sqrt (blochNormSq (staticLinBloch m k)) := by
            unfold blochDot; simp [Fin.sum_univ_three, hemp2]
          rw [hdot]
          set u := empPauli m (k 0) ^ 2 + empPauli m (k 1) ^ 2
          have hu : 0 ≤ u := by positivity
          have hs : 1 ≤ Real.sqrt (1 + u) := by
            rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          have hs_sq : (Real.sqrt (1 + u)) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
          rw [hnorm]
          have h1 : 1 - 1 / Real.sqrt (1 + u) ≤ u / 2 := by
            have hden : (2 : ℝ) ≤ Real.sqrt (1 + u) * (Real.sqrt (1 + u) + 1) := by
              nlinarith [hs]
            have hstep : 1 - 1 / Real.sqrt (1 + u) =
                u / (Real.sqrt (1 + u) * (Real.sqrt (1 + u) + 1)) := by
              have hne1 : Real.sqrt (1 + u) ≠ 0 := by linarith
              have hne2 : Real.sqrt (1 + u) + 1 ≠ 0 := by linarith
              field_simp [hne1, hne2]
              nlinarith [hs_sq]
            have hstep2 : u / (Real.sqrt (1 + u) * (Real.sqrt (1 + u) + 1)) ≤ u / 2 :=
              div_le_div_of_nonneg_left hu (by norm_num) hden
            linarith [hstep, hstep2]
          linarith
      exact mul_le_mul_of_nonneg_left hinf_le (staticPauliPMF_nonneg hr_phys k)
    · have hpmf0 : staticPauliPMF m ![0, 0, 1] k = 0 := by
        unfold staticPauliPMF binomPMF
        have hlt : k 2 < ⟨m, Nat.lt_succ_self m⟩ :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (k 2).2) hk2
        have hsub : m - (k 2).1 ≠ 0 := by
          have : (k 2).1 < m := hlt
          omega
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hzero : (1 - (1 + (1 : ℝ)) / 2) ^ (m - (k 2).1) = 0 := by
          rw [show (1 - (1 + (1 : ℝ)) / 2 : ℝ) = 0 by norm_num, zero_pow hsub]
        rw [hzero, mul_zero, mul_zero]
      rw [hpmf0, zero_mul, zero_mul]
  calc expectedStaticInfidelity m ![0, 0, 1]
      ≤ ∑ k : Fin 3 → Fin (m + 1),
          staticPauliPMF m ![0, 0, 1] k * ((empPauli m (k 0) ^ 2 + empPauli m (k 1) ^ 2) / 4) :=
        Finset.sum_le_sum fun k _ => hpoint k
    _ = (1 / 4 : ℝ) * (1 / (m : ℝ) + 1 / (m : ℝ)) := by
        rw [staticPauli_sum_split]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsum0 := binomPMF_sum_eq_one m ((1 + (0 : ℝ)) / 2)
        have hsum1 := binomPMF_sum_eq_one m ((1 + (1 : ℝ)) / 2)
        have hvar0 : ∑ k : Fin (m + 1), binomPMF m ((1 + (0 : ℝ)) / 2) k * empPauli m k ^ 2 =
            1 / (m : ℝ) := by
          simpa using empPauli_variance hm 0
        have hterm : ∀ k0 k1 k2,
            staticPauliPMF m ![0, 0, 1] ![k0, k1, k2] *
                ((empPauli m k0 ^ 2 + empPauli m k1 ^ 2) / 4) =
              (1 / 4 : ℝ) *
                ((binomPMF m ((1 + (0 : ℝ)) / 2) k0 * empPauli m k0 ^ 2) *
                    binomPMF m ((1 + (0 : ℝ)) / 2) k1 * binomPMF m ((1 + (1 : ℝ)) / 2) k2 +
                 binomPMF m ((1 + (0 : ℝ)) / 2) k0 *
                    (binomPMF m ((1 + (0 : ℝ)) / 2) k1 * empPauli m k1 ^ 2) *
                    binomPMF m ((1 + (1 : ℝ)) / 2) k2) := by
          intro k0 k1 k2
          unfold staticPauliPMF
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring
        simp_rw [hterm]
        simp_rw [← Finset.mul_sum]
        simp_rw [Finset.sum_add_distrib, sum_prod3, hsum0, hsum1, hvar0]
        ring
    _ = 1 / (2 * (m : ℝ)) := by ring

/-! ### Section 3: Reduced Two-Stage Adaptive Protocol — Uniform `O(1/N)` Bound -/

/-- Unit adaptive measurement axis selected from the Stage-1 Bloch estimate `v`:
`v / ‖v‖` when `v ≠ 0`, and the default `z`-axis `(0, 0, 1)` when `v = 0`. -/
public def adaptAxis (v : BlochVec) : BlochVec :=
  if blochNormSq v = 0 then ![0, 0, 1]
  else fun i => v i / Real.sqrt (blochNormSq v)

/-- The adaptive measurement axis always has unit Euclidean norm. -/
public theorem adaptAxis_normSq (v : BlochVec) : blochNormSq (adaptAxis v) = 1 := by
  unfold adaptAxis
  split_ifs with h0
  · unfold blochNormSq blochDot; simp [Fin.sum_univ_three]
  · have hpos : 0 < blochNormSq v := lt_of_le_of_ne (blochNormSq_nonneg v) (Ne.symm h0)
    have hsq : (Real.sqrt (blochNormSq v)) ^ 2 = blochNormSq v := Real.sq_sqrt (le_of_lt hpos)
    have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = blochNormSq v := by
      unfold blochNormSq blochDot; simp [Fin.sum_univ_three]; ring
    set d := blochNormSq v
    unfold blochNormSq blochDot
    simp only [Fin.sum_univ_three]
    rw [show v 0 / Real.sqrt d * (v 0 / Real.sqrt d) +
          v 1 / Real.sqrt d * (v 1 / Real.sqrt d) +
          v 2 / Real.sqrt d * (v 2 / Real.sqrt d) =
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (Real.sqrt d) ^ 2 by ring]
    rw [hsum, hsq, div_self (ne_of_gt hpos)]

/-- Exact deterministic alignment inequality: for ANY Bloch vector `r` and ANY Stage-1
estimate `v`, the transverse squared component `‖r‖² - (r · u)²` along `u = adaptAxis v`
is bounded above by `‖v - r‖²` (with no singularity at `r = 0` or `v = 0`). -/
public theorem orth_proj_normSq_le (r v : BlochVec) :
    blochNormSq r - (blochDot r (adaptAxis v)) ^ 2 ≤ blochNormSq (fun i => v i - r i) := by
  unfold adaptAxis
  split_ifs with h0
  · have hv0 : ∀ i : Fin 3, v i = 0 := by
      intro i
      have hi : v i * v i ≤ blochNormSq v := by
        unfold blochNormSq blochDot
        exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      rw [h0] at hi
      nlinarith [mul_self_nonneg (v i)]
    have hdiff : blochNormSq (fun i => v i - r i) = blochNormSq r := by
      unfold blochNormSq blochDot
      simp only [Fin.sum_univ_three, hv0]
      ring
    rw [hdiff]
    nlinarith [sq_nonneg (blochDot r ![0, 0, 1])]
  · have hpos : 0 < blochNormSq v := lt_of_le_of_ne (blochNormSq_nonneg v) (Ne.symm h0)
    have hsq : (Real.sqrt (blochNormSq v)) ^ 2 = blochNormSq v := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (blochNormSq v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hdot : blochDot r (fun i => v i / Real.sqrt (blochNormSq v)) =
        blochDot r v / Real.sqrt (blochNormSq v) := by
      unfold blochDot; simp [Fin.sum_univ_three]; ring
    rw [hdot, div_pow, hsq]
    have hdiff : blochNormSq (fun i => v i - r i) =
        blochNormSq v + blochNormSq r - 2 * blochDot r v := by
      unfold blochNormSq blochDot; simp [Fin.sum_univ_three]; ring
    rw [hdiff]
    -- Need: ‖r‖² - (r·v)² / ‖v‖² ≤ ‖v‖² + ‖r‖² - 2 (r·v), i.e. 0 ≤ (‖v‖² - r·v)² / ‖v‖²
    have hnonneg : 0 ≤ (blochNormSq v - blochDot r v) ^ 2 / blochNormSq v := by positivity
    have hid : blochNormSq v + blochNormSq r - 2 * blochDot r v -
        (blochNormSq r - (blochDot r v) ^ 2 / blochNormSq v) =
        (blochNormSq v - blochDot r v) ^ 2 / blochNormSq v := by
      field_simp [ne_of_gt hpos]; ring
    linarith [hnonneg, hid]

/-- Stage-2 conditional infidelity bound: given any physical true state `r` and any unit
measurement axis `u` (`‖u‖² = 1`), measuring `N₁ ≥ 1` copies along `u` and forming the
physical estimator `r̂ = ŝ u` achieves exact `(1 - s²)` cancellation, yielding
`𝔼[1 - F(ρ(r), ρ(ŝ u)) | u] ≤ (3 / 4) (‖r‖² - (r · u)²) + 9 / (4 N₁)`. -/
public theorem stage2_conditional_infidelity_le {N₁ : ℕ} (hN₁ : 0 < N₁)
    {r u : BlochVec} (hr : IsPhysicalBloch r) (hu : blochNormSq u = 1) :
    ∑ k : Fin (N₁ + 1),
      binomPMF N₁ ((1 + blochDot r u) / 2) k *
        qubitInfidelity r (fun i => empPauli N₁ k * u i) ≤
      (3 / 4 : ℝ) * (blochNormSq r - (blochDot r u) ^ 2) + 9 / (4 * (N₁ : ℝ)) := by
  have hN₁R : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  set s := blochDot r u
  have hs_sq_le_r : s ^ 2 ≤ blochNormSq r := by
    have hcs := blochDot_sq_le r u
    rw [hu, mul_one] at hcs
    exact hcs
  have hs_sq_le_one : s ^ 2 ≤ 1 := le_trans hs_sq_le_r hr
  have hp0 : 0 ≤ (1 + s) / 2 := by nlinarith [sq_nonneg (s + 1)]
  have hp1 : (1 + s) / 2 ≤ 1 := by nlinarith [sq_nonneg (s - 1)]
  -- For every outcome k, |empPauli N₁ k| ≤ 1 so ŝ u is physical
  have hshat_le : ∀ k : Fin (N₁ + 1), (empPauli N₁ k) ^ 2 ≤ 1 := by
    intro k
    unfold empPauli
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk1 : (k.1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.2
    have hlo : -1 ≤ 2 * (k.1 : ℝ) / (N₁ : ℝ) - 1 := by
      have : 0 ≤ 2 * (k.1 : ℝ) / (N₁ : ℝ) := by positivity
      linarith
    have hhi : 2 * (k.1 : ℝ) / (N₁ : ℝ) - 1 ≤ 1 := by
      have h1 : (k.1 : ℝ) / (N₁ : ℝ) ≤ 1 := (div_le_one hN₁R).mpr hk1
      have h2 : 2 * (k.1 : ℝ) / (N₁ : ℝ) = 2 * ((k.1 : ℝ) / (N₁ : ℝ)) := by ring
      linarith
    nlinarith
  have hnorm_su : ∀ k : Fin (N₁ + 1), blochNormSq (fun i => empPauli N₁ k * u i) = (empPauli N₁ k) ^ 2 := by
    intro k
    unfold blochNormSq blochDot
    simp only [Fin.sum_univ_three]
    have hu' : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
      unfold blochNormSq blochDot at hu; simpa [Fin.sum_univ_three] using hu
    linear_combination (empPauli N₁ k) ^ 2 * hu'
  have hdiff_su : ∀ k : Fin (N₁ + 1),
      blochNormSq (fun i => empPauli N₁ k * u i - r i) =
        (empPauli N₁ k - s) ^ 2 + (blochNormSq r - s ^ 2) := by
    intro k
    unfold blochNormSq blochDot
    simp only [Fin.sum_univ_three]
    have hu' : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
      unfold blochNormSq blochDot at hu; simpa [Fin.sum_univ_three] using hu
    have hs' : r 0 * u 0 + r 1 * u 1 + r 2 * u 2 = s := by
      dsimp only [s]; unfold blochDot; simp [Fin.sum_univ_three]
    linear_combination (empPauli N₁ k) ^ 2 * hu' - 2 * empPauli N₁ k * hs'
  -- Bound the alignment root difference: (√(1 - s²) - √(1 - ‖r‖²))² ≤ ‖r‖² - s²
  have halign_root :
      (Real.sqrt (1 - s ^ 2) - Real.sqrt (1 - blochNormSq r)) ^ 2 ≤ blochNormSq r - s ^ 2 := by
    have ha : 0 ≤ 1 - blochNormSq r := sub_nonneg.mpr hr
    have hb : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs_sq_le_one
    have hab : Real.sqrt (1 - blochNormSq r) ≤ Real.sqrt (1 - s ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [hs_sq_le_r])
    have hsqa : (Real.sqrt (1 - blochNormSq r)) ^ 2 = 1 - blochNormSq r := Real.sq_sqrt ha
    have hsqb : (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hb
    nlinarith [hab, Real.sqrt_nonneg (1 - blochNormSq r), hsqa, hsqb]
  -- Split into |s| = 1 (deterministic Stage 2) and |s| < 1 (exact (1 - s²) cancellation)
  by_cases hs1 : s ^ 2 = 1
  · have hr1 : blochNormSq r = 1 := le_antisymm hr (by linarith [hs_sq_le_r, hs1])
    have hpoint : ∀ k : Fin (N₁ + 1),
        binomPMF N₁ ((1 + s) / 2) k * qubitInfidelity r (fun i => empPauli N₁ k * u i) = 0 := by
      intro k
      rcases sq_eq_one_iff.mp hs1 with hs_pos | hs_neg
      · by_cases hk : k.1 = N₁
        · have hshat1 : empPauli N₁ k = 1 := by
            unfold empPauli; rw [hk]; field_simp [ne_of_gt hN₁R]; ring
          have hphys_k : IsPhysicalBloch (fun i => empPauli N₁ k * u i) := by
            unfold IsPhysicalBloch; rw [hnorm_su, hshat1]; norm_num
          rw [qubitInfidelity_eq_hemisphere_sq hr hphys_k, hdiff_su, hnorm_su, hshat1, hs_pos, hr1]
          norm_num
        · have hpmf0 : binomPMF N₁ ((1 + s) / 2) k = 0 := by
            unfold binomPMF; rw [hs_pos]
            have hsub : N₁ - k.1 ≠ 0 := by have := Nat.lt_succ_iff.mp k.2; omega
            rw [show (1 - (1 + (1 : ℝ)) / 2 : ℝ) = 0 by norm_num, zero_pow hsub, mul_zero]
          rw [hpmf0, zero_mul]
      · by_cases hk : k.1 = 0
        · have hshat1 : empPauli N₁ k = -1 := by
            unfold empPauli; rw [hk]; simp
          have hphys_k : IsPhysicalBloch (fun i => empPauli N₁ k * u i) := by
            unfold IsPhysicalBloch; rw [hnorm_su, hshat1]; norm_num
          rw [qubitInfidelity_eq_hemisphere_sq hr hphys_k, hdiff_su, hnorm_su, hshat1, hs_neg, hr1]
          norm_num
        · have hpmf0 : binomPMF N₁ ((1 + s) / 2) k = 0 := by
            unfold binomPMF; rw [hs_neg]
            rw [show ((1 + (-1 : ℝ)) / 2 : ℝ) = 0 by norm_num, zero_pow hk, mul_zero, zero_mul]
          rw [hpmf0, zero_mul]
    simp_rw [hpoint, Finset.sum_const_zero]
    rw [hr1, hs1]
    positivity
  · have hs_lt : 0 < 1 - s ^ 2 := lt_of_le_of_ne (sub_nonneg.mpr hs_sq_le_one) (by
      intro h; exact hs1 (by linarith))
    have hpoint : ∀ k : Fin (N₁ + 1),
        qubitInfidelity r (fun i => empPauli N₁ k * u i) ≤
          (3 / 4 : ℝ) * (blochNormSq r - s ^ 2) +
            ((1 / 4 : ℝ) + 2 / (1 - s ^ 2)) * (empPauli N₁ k - s) ^ 2 := by
      intro k
      have hphys_k : IsPhysicalBloch (fun i => empPauli N₁ k * u i) := by
        unfold IsPhysicalBloch; rw [hnorm_su]; exact hshat_le k
      rw [qubitInfidelity_eq_hemisphere_sq hr hphys_k, hdiff_su, hnorm_su]
      -- Bound (√(1 - ŝ²) - √(1 - s²))² ≤ 4 (ŝ - s)² / (1 - s²)
      have hroot_s : (Real.sqrt (1 - (empPauli N₁ k) ^ 2) - Real.sqrt (1 - s ^ 2)) ^ 2 ≤
          4 * (empPauli N₁ k - s) ^ 2 / (1 - s ^ 2) := by
        have ha : 0 ≤ 1 - (empPauli N₁ k) ^ 2 := sub_nonneg.mpr (hshat_le k)
        have hden_pos : 0 < Real.sqrt (1 - (empPauli N₁ k) ^ 2) + Real.sqrt (1 - s ^ 2) :=
          add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hs_lt)
        have hden_ge : 1 - s ^ 2 ≤ (Real.sqrt (1 - (empPauli N₁ k) ^ 2) + Real.sqrt (1 - s ^ 2)) ^ 2 := by
          have hsq : (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (le_of_lt hs_lt)
          nlinarith [Real.sqrt_nonneg (1 - (empPauli N₁ k) ^ 2), Real.sqrt_nonneg (1 - s ^ 2), hsq]
        have hnum_eq :
            (Real.sqrt (1 - (empPauli N₁ k) ^ 2) - Real.sqrt (1 - s ^ 2)) *
              (Real.sqrt (1 - (empPauli N₁ k) ^ 2) + Real.sqrt (1 - s ^ 2)) =
              s ^ 2 - (empPauli N₁ k) ^ 2 := by
          have hsq1 := Real.sq_sqrt ha
          have hsq2 := Real.sq_sqrt (le_of_lt hs_lt)
          nlinarith [hsq1, hsq2]
        have hsum_sq : (s + empPauli N₁ k) ^ 2 ≤ 4 := by
          have h1 : s ^ 2 ≤ 1 := hs_sq_le_one
          have h2 : (empPauli N₁ k) ^ 2 ≤ 1 := hshat_le k
          nlinarith [sq_nonneg (s - empPauli N₁ k)]
        have hprod_le :
            (Real.sqrt (1 - (empPauli N₁ k) ^ 2) - Real.sqrt (1 - s ^ 2)) ^ 2 * (1 - s ^ 2) ≤
              4 * (empPauli N₁ k - s) ^ 2 := by
          calc (Real.sqrt (1 - (empPauli N₁ k) ^ 2) - Real.sqrt (1 - s ^ 2)) ^ 2 * (1 - s ^ 2)
              ≤ (Real.sqrt (1 - (empPauli N₁ k) ^ 2) - Real.sqrt (1 - s ^ 2)) ^ 2 *
                  (Real.sqrt (1 - (empPauli N₁ k) ^ 2) + Real.sqrt (1 - s ^ 2)) ^ 2 :=
                mul_le_mul_of_nonneg_left hden_ge (sq_nonneg _)
            _ = (s ^ 2 - (empPauli N₁ k) ^ 2) ^ 2 := by
                rw [← mul_pow, hnum_eq]
            _ = (s + empPauli N₁ k) ^ 2 * (empPauli N₁ k - s) ^ 2 := by ring
            _ ≤ 4 * (empPauli N₁ k - s) ^ 2 :=
                mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
        exact (le_div_iff₀ hs_lt).mpr hprod_le
      have htri : (Real.sqrt (1 - (empPauli N₁ k) ^ 2) - Real.sqrt (1 - blochNormSq r)) ^ 2 ≤
          2 * (Real.sqrt (1 - (empPauli N₁ k) ^ 2) - Real.sqrt (1 - s ^ 2)) ^ 2 +
            2 * (Real.sqrt (1 - s ^ 2) - Real.sqrt (1 - blochNormSq r)) ^ 2 := by
        nlinarith [sq_nonneg
          ((Real.sqrt (1 - (empPauli N₁ k) ^ 2) - Real.sqrt (1 - s ^ 2)) -
           (Real.sqrt (1 - s ^ 2) - Real.sqrt (1 - blochNormSq r)))]
      have hrew : (2 * (4 * (empPauli N₁ k - s) ^ 2 / (1 - s ^ 2))) / 4 =
          (2 / (1 - s ^ 2)) * (empPauli N₁ k - s) ^ 2 := by ring
      linarith [htri, hroot_s, halign_root, hrew]
    calc ∑ k : Fin (N₁ + 1),
            binomPMF N₁ ((1 + s) / 2) k * qubitInfidelity r (fun i => empPauli N₁ k * u i)
        ≤ ∑ k : Fin (N₁ + 1),
            binomPMF N₁ ((1 + s) / 2) k *
              ((3 / 4 : ℝ) * (blochNormSq r - s ^ 2) +
                ((1 / 4 : ℝ) + 2 / (1 - s ^ 2)) * (empPauli N₁ k - s) ^ 2) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hpoint k) (binomPMF_nonneg N₁ hp0 hp1 k)
      _ = (3 / 4 : ℝ) * (blochNormSq r - s ^ 2) * (∑ k, binomPMF N₁ ((1 + s) / 2) k) +
          ((1 / 4 : ℝ) + 2 / (1 - s ^ 2)) *
            (∑ k, binomPMF N₁ ((1 + s) / 2) k * (empPauli N₁ k - s) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (3 / 4 : ℝ) * (blochNormSq r - s ^ 2) +
          ((1 / 4 : ℝ) + 2 / (1 - s ^ 2)) * ((1 - s ^ 2) / (N₁ : ℝ)) := by
          rw [binomPMF_sum_eq_one, empPauli_variance hN₁ s]; ring
      _ = (3 / 4 : ℝ) * (blochNormSq r - s ^ 2) + ((1 - s ^ 2) / 4 + 2) / (N₁ : ℝ) := by
          have hne : 1 - s ^ 2 ≠ 0 := ne_of_gt hs_lt
          field_simp [hne, ne_of_gt hN₁R]
      _ ≤ (3 / 4 : ℝ) * (blochNormSq r - s ^ 2) + 9 / (4 * (N₁ : ℝ)) := by
          have hnum : (1 - s ^ 2) / 4 + 2 ≤ 9 / 4 := by nlinarith [sq_nonneg s]
          have hdiv : ((1 - s ^ 2) / 4 + 2) / (N₁ : ℝ) ≤ (9 / 4) / (N₁ : ℝ) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hN₁R)
          have hrew : (9 / 4 : ℝ) / (N₁ : ℝ) = 9 / (4 * (N₁ : ℝ)) := by ring
          linarith [hdiv, hrew]

/-- Exact expected infidelity of Mahler et al.'s reduced two-stage adaptive qubit
tomography protocol:
- Stage 1 measures `m₀` copies along each of `(σ_x, σ_y, σ_z)` (`N₀ = 3 m₀` copies, 3 settings);
- Stage 2 measures `N₁` copies along the single adaptive axis `u = adaptAxis r̂₀` (1 extra setting,
  4 settings total) and outputs the automatically physical Bloch state `ŝ u`. -/
public def expectedAdaptiveInfidelity (m₀ N₁ : ℕ) (r : BlochVec) : ℝ :=
  ∑ k : Fin 3 → Fin (m₀ + 1),
    staticPauliPMF m₀ r k *
      ∑ j : Fin (N₁ + 1),
        binomPMF N₁ ((1 + blochDot r (adaptAxis (staticLinBloch m₀ k))) / 2) j *
          qubitInfidelity r (fun i => empPauli N₁ j * adaptAxis (staticLinBloch m₀ k) i)

/-- **Main Theorem (Mahler et al. 2013)**: Non-asymptotic uniform `O(1/N)` worst-case
infidelity upper bound for reduced two-stage adaptive qubit tomography.
For EVERY physical qubit state `r` (`‖r‖² ≤ 1`), EVERY `m₀ ≥ 1` (`N₀ = 3 m₀`),
and EVERY `N₁ ≥ 1` (`N = 3 m₀ + N₁`),
`𝔼[1 - F(ρ(r), ρ(r̂_adapt))] ≤ 9 / (4 m₀) + 9 / (4 N₁) = 27 / (4 N₀) + 9 / (4 N₁)`. -/
public theorem adaptiveQubit_uniform_infidelity_bound {m₀ N₁ : ℕ}
    (hm₀ : 0 < m₀) (hN₁ : 0 < N₁) {r : BlochVec} (hr : IsPhysicalBloch r) :
    expectedAdaptiveInfidelity m₀ N₁ r ≤
      9 / (4 * (m₀ : ℝ)) + 9 / (4 * (N₁ : ℝ)) := by
  have hm₀R : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hstep1 : expectedAdaptiveInfidelity m₀ N₁ r ≤
      ∑ k : Fin 3 → Fin (m₀ + 1),
        staticPauliPMF m₀ r k *
          ((3 / 4 : ℝ) * blochNormSq (fun i => staticLinBloch m₀ k i - r i) +
            9 / (4 * (N₁ : ℝ))) := by
    unfold expectedAdaptiveInfidelity
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (staticPauliPMF_nonneg hr k)
    have h2 := stage2_conditional_infidelity_le hN₁ hr (adaptAxis_normSq (staticLinBloch m₀ k))
    have h1 := orth_proj_normSq_le r (staticLinBloch m₀ k)
    linarith
  have hsum_pmf : ∑ k : Fin 3 → Fin (m₀ + 1), staticPauliPMF m₀ r k = 1 := by
    rw [staticPauli_sum_split]
    unfold staticPauliPMF
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [sum_prod3, binomPMF_sum_eq_one, binomPMF_sum_eq_one, binomPMF_sum_eq_one]
    ring
  calc expectedAdaptiveInfidelity m₀ N₁ r
      ≤ ∑ k : Fin 3 → Fin (m₀ + 1),
          staticPauliPMF m₀ r k *
            ((3 / 4 : ℝ) * blochNormSq (fun i => staticLinBloch m₀ k i - r i) +
              9 / (4 * (N₁ : ℝ))) := hstep1
    _ = (3 / 4 : ℝ) *
          (∑ k : Fin 3 → Fin (m₀ + 1),
            staticPauliPMF m₀ r k * blochNormSq (fun i => staticLinBloch m₀ k i - r i)) +
        (9 / (4 * (N₁ : ℝ))) * (∑ k : Fin 3 → Fin (m₀ + 1), staticPauliPMF m₀ r k) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = (3 / 4 : ℝ) * ((3 - blochNormSq r) / (m₀ : ℝ)) + 9 / (4 * (N₁ : ℝ)) := by
        rw [staticPauli_expected_normSq_error hm₀ r, hsum_pmf, mul_one]
    _ ≤ 9 / (4 * (m₀ : ℝ)) + 9 / (4 * (N₁ : ℝ)) := by
        have hr0 := blochNormSq_nonneg r
        have h1 : (3 - blochNormSq r) / (m₀ : ℝ) ≤ 3 / (m₀ : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hm₀R)
        have hrew : (3 / 4 : ℝ) * (3 / (m₀ : ℝ)) = 9 / (4 * (m₀ : ℝ)) := by ring
        linarith [h1, hrew]

/-- Equal-split `α = 1/2` uniform `O(1/N)` corollary: with `N₀ = 3 m` Stage-1 copies and
`N₁ = 3 m` Stage-2 copies (`N = 6 m` total copies, `α = N₀ / N = 1/2`), every physical
qubit state achieves `𝔼[1 - F] ≤ 18 / N`. -/
public theorem adaptiveQubit_half_split_uniform_rate {m : ℕ} (hm : 0 < m)
    {r : BlochVec} (hr : IsPhysicalBloch r) :
    expectedAdaptiveInfidelity m (3 * m) r ≤ 18 / (6 * (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h := adaptiveQubit_uniform_infidelity_bound hm (by omega : 0 < 3 * m) hr
  have hrew : 9 / (4 * (m : ℝ)) + 9 / (4 * ((3 * m : ℕ) : ℝ)) = 18 / (6 * (m : ℝ)) := by
    push_cast
    field_simp [ne_of_gt hmR]
    ring
  linarith [h, hrew]

/-- Arbitrary constant-fraction `α ∈ (0, 1)` uniform `O(1/N)` asymptotic corollary:
for any `α ∈ (0, 1)` and `N₀ = 3 m₀, N₁ = N - N₀` satisfying `m₀ ≥ (α / 6) N` and
`N₁ ≥ ((1 - α) / 2) N`, every physical qubit state achieves
`𝔼[1 - F] ≤ (27 / (2 α) + 9 / (2 (1 - α))) / N`. -/
public theorem adaptiveQubit_constant_fraction_rate {m₀ N₁ : ℕ} {α N : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 < N)
    (hm₀ : 0 < m₀) (hN₁ : 0 < N₁)
    (hfrac0 : (α / 6) * N ≤ (m₀ : ℝ)) (hfrac1 : ((1 - α) / 2) * N ≤ (N₁ : ℝ))
    {r : BlochVec} (hr : IsPhysicalBloch r) :
    expectedAdaptiveInfidelity m₀ N₁ r ≤
      (27 / (2 * α) + 9 / (2 * (1 - α))) / N := by
  have h := adaptiveQubit_uniform_infidelity_bound hm₀ hN₁ hr
  have h1 : 9 / (4 * (m₀ : ℝ)) ≤ (27 / (2 * α)) / N := by
    have hden : 0 < 4 * ((α / 6) * N) := by positivity
    calc 9 / (4 * (m₀ : ℝ))
        ≤ 9 / (4 * ((α / 6) * N)) :=
          div_le_div_of_nonneg_left (by norm_num) hden (by linarith)
      _ = (27 / (2 * α)) / N := by
          field_simp [ne_of_gt hα0, ne_of_gt hN]; ring
  have h2 : 9 / (4 * (N₁ : ℝ)) ≤ (9 / (2 * (1 - α))) / N := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hden : 0 < 4 * (((1 - α) / 2) * N) := by positivity
    calc 9 / (4 * (N₁ : ℝ))
        ≤ 9 / (4 * (((1 - α) / 2) * N)) :=
          div_le_div_of_nonneg_left (by norm_num) hden (by linarith)
      _ = (9 / (2 * (1 - α))) / N := by
          field_simp [ne_of_gt h1α, ne_of_gt hN]; ring
  linarith [h, h1, h2, add_div (27 / (2 * α)) (9 / (2 * (1 - α))) N]

/-- Known-basis oracle bound (Protocol 4 in Simulation Results, PDF p. 3):
when the measurement axis `u` is already aligned with the true state (`‖r‖² = (r · u)²`),
the alignment term vanishes identically and `N` copies along `u` achieve `𝔼[1 - F] ≤ 9 / (4 N)`. -/
public theorem knownBasis_oracle_infidelity_bound {N : ℕ} (hN : 0 < N)
    {r u : BlochVec} (hr : IsPhysicalBloch r) (hu : blochNormSq u = 1)
    (haligned : blochNormSq r = (blochDot r u) ^ 2) :
    ∑ k : Fin (N + 1),
      binomPMF N ((1 + blochDot r u) / 2) k *
        qubitInfidelity r (fun i => empPauli N k * u i) ≤
      9 / (4 * (N : ℝ)) := by
  have h := stage2_conditional_infidelity_le hN hr hu
  rw [haligned, sub_self, mul_zero, zero_add] at h
  exact h

/-! ### Section 4: Schedule Comparison, Resource Settings & Misalignment Scaling -/

/-- Exact schedule prefactor optimization (PDF p. 2 & Fig. 2 inset):
for `N₀ = α N` (`0 < α < 1`, `N > 0`), the small-eigenvalue adaptive error scale
`1 / √(N₀ (N - N₀))` equals `1 / (√(α (1 - α)) N)` and is uniquely minimized at `α = 1/2`,
where it attains `2 / N`. -/
public theorem adaptive_schedule_prefactor_optimal {N α : ℝ}
    (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) :
    1 / Real.sqrt ((α * N) * (N - α * N)) = 1 / (Real.sqrt (α * (1 - α)) * N) ∧
    2 / N ≤ 1 / Real.sqrt ((α * N) * (N - α * N)) ∧
    (2 / N = 1 / Real.sqrt ((α * N) * (N - α * N)) ↔ α = 1 / 2) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hfac : (α * N) * (N - α * N) = (α * (1 - α)) * N ^ 2 := by ring
  have hsqrt : Real.sqrt ((α * N) * (N - α * N)) = Real.sqrt (α * (1 - α)) * N := by
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hN)]
  have hprod_le : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
  have hs_le : Real.sqrt (α * (1 - α)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hs_pos : 0 < Real.sqrt (α * (1 - α)) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨by rw [hsqrt], ?_, ?_⟩
  · rw [hsqrt, div_le_div_iff₀ hN (by positivity)]
    nlinarith [hs_le, hN]
  · rw [hsqrt]
    constructor
    · intro heq
      have hcross : 2 * (Real.sqrt (α * (1 - α)) * N) = N := by
        have := (div_eq_div_iff (ne_of_gt hN) (by positivity)).mp heq
        linarith
      have hs_eq : Real.sqrt (α * (1 - α)) = 1 / 2 := by nlinarith [hN]
      have hsq := congrArg (fun x => x ^ 2) hs_eq
      rw [Real.sq_sqrt (by positivity)] at hsq
      nlinarith [sq_nonneg (α - 1 / 2)]
    · intro hhalf
      rw [hhalf]
      have : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
        rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; field_simp [ne_of_gt hN]

/-- Bagan et al. (`N₀ = N^(2/3)`) sub-optimal nearly-pure scaling (PDF p. 2 & Fig. 2):
for `N ≥ 2` and `N₀ = N^(2/3)`, the Stage-2 error factor `1 / √(N₀ (N - N₀))` is strictly
larger than `N^(-5/6)` (showing why `N₀ = N^(2/3)` only achieves `O(N^(-5/6))` on
nearly-pure states, whereas `N₀ = α N` achieves `O(N^(-1))`). -/
public theorem bagan_schedule_n56_lower {N : ℝ} (hN : 2 ≤ N) :
    N ^ (-(5 / 6 : ℝ)) < 1 / Real.sqrt (N ^ (2 / 3 : ℝ) * (N - N ^ (2 / 3 : ℝ))) := by
  have hNpos : 0 < N := by linarith
  have hN1 : 1 < N := by linarith
  have hpow_lt : N ^ (2 / 3 : ℝ) < N := by
    calc N ^ (2 / 3 : ℝ) < N ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
      _ = N := Real.rpow_one N
  have hsub_pos : 0 < N - N ^ (2 / 3 : ℝ) := sub_pos.mpr hpow_lt
  have hprod_lt : N ^ (2 / 3 : ℝ) * (N - N ^ (2 / 3 : ℝ)) < N ^ (5 / 3 : ℝ) := by
    have hmul : N ^ (2 / 3 : ℝ) * N = N ^ (5 / 3 : ℝ) := by
      calc N ^ (2 / 3 : ℝ) * N = N ^ (2 / 3 : ℝ) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = N ^ ((2 / 3 : ℝ) + 1) := (Real.rpow_add hNpos _ _).symm
        _ = N ^ (5 / 3 : ℝ) := by norm_num
    nlinarith [Real.rpow_pos_of_pos hNpos (2 / 3 : ℝ), hmul]
  have hsqrt_lt : Real.sqrt (N ^ (2 / 3 : ℝ) * (N - N ^ (2 / 3 : ℝ))) < N ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_lt' (Real.rpow_pos_of_pos hNpos (5 / 6 : ℝ))]
    have hsq : (N ^ (5 / 6 : ℝ)) ^ 2 = N ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (N ^ (5 / 6 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hNpos)]
      norm_num
    rw [hsq]
    exact hprod_lt
  have hinv_eq : N ^ (-(5 / 6 : ℝ)) = 1 / N ^ (5 / 6 : ℝ) := by
    rw [Real.rpow_neg (le_of_lt hNpos), one_div]
  rw [hinv_eq]
  exact one_div_lt_one_div_of_lt
    (Real.sqrt_pos.mpr (mul_pos (Real.rpow_pos_of_pos hNpos _) hsub_pos)) hsqrt_lt

/-- Resource setting-count accounting (PDF pp. 1, 4): static Pauli tomography uses 3 settings,
reduced adaptive tomography uses `3 + 1 = 4` settings (just one extra setting), and full
adaptive tomography uses `3 + 3 = 6` settings. -/
public theorem adaptive_setting_counts :
    let staticSettings : ℕ := 3
    let reducedAdaptiveSettings : ℕ := staticSettings + 1
    let fullAdaptiveSettings : ℕ := staticSettings + 3
    reducedAdaptiveSettings = 4 ∧ fullAdaptiveSettings = 6 ∧
      reducedAdaptiveSettings < fullAdaptiveSettings := by
  decide

/-- Supplementary Material systematic misalignment robustness (PDF pp. 5–8):
if a pure qubit state `r = (0, 0, 1)` is measured along a waveplate-misaligned axis
`u(E) = (sin E, 0, cos E)` with angular error `E`, then the resulting infidelity of the
ideal large-`N` adaptive estimate `(r · u(E)) u(E)` is `(1/2) sin² E ≤ E² / 2`
(quadratic in `E`, matching Fig. 7 slope `2.0`), whereas rotating a static pure estimate
by angle `E` in the radial direction of a non-aligned axis yields linear infidelity
`Θ(E)` (slope `1.0`). -/
public theorem systematic_misalignment_quadratic_adaptive (E : ℝ) :
    let r : BlochVec := ![0, 0, 1]
    let u : BlochVec := ![Real.sin E, 0, Real.cos E]
    qubitInfidelity r (fun i => blochDot r u * u i) = (Real.sin E) ^ 2 / 2 ∧
    qubitInfidelity r (fun i => blochDot r u * u i) ≤ E ^ 2 / 2 := by
  intro r u
  have hr : IsPureBloch r := by
    unfold IsPureBloch blochNormSq blochDot r; simp [Fin.sum_univ_three]
  have hdot : blochDot r u = Real.cos E := by
    unfold blochDot r u; simp [Fin.sum_univ_three]
  have hinf : qubitInfidelity r (fun i => blochDot r u * u i) = (Real.sin E) ^ 2 / 2 := by
    rw [qubitInfidelity_pure_exact hr]
    have hdot2 : blochDot r (fun i => blochDot r u * u i) = (Real.cos E) ^ 2 := by
      rw [hdot]; unfold blochDot r u; simp [Fin.sum_univ_three]; ring
    rw [hdot2]
    have hsc := Real.sin_sq_add_cos_sq E
    linarith
  refine ⟨hinf, ?_⟩
  rw [hinf]
  have hsin : |Real.sin E| ≤ |E| := Real.abs_sin_le_abs
  have hsq : (Real.sin E) ^ 2 ≤ E ^ 2 := by
    have : |Real.sin E| ^ 2 ≤ |E| ^ 2 := by nlinarith [abs_nonneg (Real.sin E), abs_nonneg E]
    simpa [sq_abs] using this
  linarith

/-! ### Section 5: Remaining Confirmed Source Errata (`e003` and `e004`) -/

/-- Confirmed erratum `e003` (Eq. (8), PDF p. 3): the printed pure-state vector
`|↗⟩ = (1/2) (√3, 1/√3 - 2i/√6)ᵀ` is normalized (`‖|↗⟩‖² = 1`) and has
`⟨σ_x⟩ = 1/2` and `⟨σ_z⟩ = 1/2`, but has `⟨σ_y⟩ = -1/√2 ≠ +1/√2` (opposite sign from the
text's claimed Bloch vector `(0.5, 1/√2, 0.5)`). -/
public theorem erratum_e003_eq8_sigmaY_sign :
    let α : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    let β : ℂ := (((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) - ((1 / Real.sqrt 6 : ℝ) : ℂ) * Complex.I)
    Complex.normSq α + Complex.normSq β = 1 ∧
    2 * (starRingEnd ℂ α * β).re = 1 / 2 ∧
    Complex.normSq α - Complex.normSq β = 1 / 2 ∧
    2 * (starRingEnd ℂ α * β).im = -(1 / Real.sqrt 2) ∧
    2 * (starRingEnd ℂ α * β).im ≠ 1 / Real.sqrt 2 := by
  intro α β
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hs6_ne : Real.sqrt 6 ≠ 0 := by positivity
  have hmul23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hna : Complex.normSq α = 3 / 4 := by
    dsimp only [α]
    rw [Complex.normSq_ofReal]
    field_simp
    nlinarith [hs3]
  have hnb : Complex.normSq β = 1 / 4 := by
    dsimp only [β]
    have hre : β.re = 1 / (2 * Real.sqrt 3) := by
      simp only [β, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero]
      ring
    have him : β.im = -(1 / Real.sqrt 6) := by
      simp only [β, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_sub]
    rw [Complex.normSq_apply, hre, him]
    field_simp [hs3_ne, hs6_ne]
    nlinarith [hs3, hs6]
  have hprod_re : (starRingEnd ℂ α * β).re = 1 / 4 := by
    have hαc : starRingEnd ℂ α = α := Complex.conj_ofReal _
    rw [hαc]
    simp only [α, β, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      zero_mul, zero_sub]
    field_simp [hs3_ne]
    ring
  have hprod_im : (starRingEnd ℂ α * β).im = -(1 / (2 * Real.sqrt 2)) := by
    have hαc : starRingEnd ℂ α = α := Complex.conj_ofReal _
    rw [hαc]
    simp only [α, β, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      zero_mul, zero_sub, add_zero]
    rw [← hmul23]
    field_simp [hs2_ne, hs3_ne]
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [hprod_im]; field_simp [hs2_ne]
  · rw [hprod_im]
    intro heq
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    have hneg : 2 * -(1 / (2 * Real.sqrt 2)) = -(1 / Real.sqrt 2) := by ring
    linarith

/-- Confirmed erratum `e004` (Experimental Results, PDF p. 4): for any orthonormal basis
`{|ψ₁⟩, |ψ₂⟩}`, the printed rotated basis states `|ψ_{3/4}⟩ = (1/2)(|ψ₁⟩ ± |ψ₂⟩)` and
`|ψ_{5/6}⟩ = (1/2)(|ψ₁⟩ ± i|ψ₂⟩)` have squared norm `1/2 ≠ 1` (missing `√2`, should be
`1/√2`). -/
public theorem erratum_e004_p4_basis_normalization :
    ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2) ∧
    ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 ≠ 1) ∧
    ((1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end

end

end QatlibQuantumMeasurement.Papers.AdaptiveQubit13
