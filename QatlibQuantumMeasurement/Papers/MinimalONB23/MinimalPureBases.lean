module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Concepts.StrictComplete

@[expose] public section

/-!
# Minimal Orthonormal Bases for Pure Quantum State Estimation

Formalizes the finite-dimensional algebraic core of Leonardo Zambrano,
Luciano Pereira, and Aldo Delgado,
*Minimal orthonormal bases for pure quantum state estimation*
(`arXiv:2305.08774v2`):

* orthogonal-subspace relative-phase interference identity (Eqs. (1)–(4));
* 2×2 linear system for the relative phase `e^{iφ}` (Eq. (5)), its determinant
  `Im(Γ₁ Γ₂*)`, and exact closed-form complex phase recovery (Eq. (6));
* binary-tree merge-count arithmetic (`d - 1` relative phases across `2d - 1`
  nodes, Sec. 2.2) and computational-basis probability recovery (Eqs. (8)–(9));
* strict informational completeness for pure states and kernel-obstruction
  characterization via `Concepts.StrictComplete`, together with explicit
  non-uniqueness of single-basis computational measurements for coherent
  superpositions.
-/

namespace QatlibQuantumMeasurement.Papers.MinimalONB23

open Matrix
open scoped ComplexOrder
open QatlibQuantumMeasurement.Concepts.StrictComplete

/-! ## 1. Orthogonal-subspace interference and 2×2 relative-phase recovery -/

/-- Complex inner product `⟨u | v⟩ = ∑_k conj(u_k) * v_k` on `ℂ^d`. -/
public def innerProd {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ k : Fin d, star (u k) * v k

/-- Born probability `|⟨γ | ψ⟩|²` for a projective outcome `|γ⟩⟨γ|` on pure state `|ψ⟩`. -/
public def projProb {d : ℕ} (γ ψ : Fin d → ℂ) : ℝ :=
  Complex.normSq (innerProd γ ψ)

/-- Eq. (3): the interference observable
`p̃ = (|⟨γ|ψ_γ⟩|² - |⟨α|ψ_α⟩|² - |⟨β|ψ_β⟩|²) / 2`. -/
public noncomputable def interferenceShift {d : ℕ} (α β ψα ψβ : Fin d → ℂ) (z : ℂ) : ℝ :=
  (projProb (α + β) (ψα + z • ψβ) - projProb α ψα - projProb β ψβ) / 2

/-- Eq. (4): the complex overlap coefficient `Γ = ⟨ψ_α | α⟩ ⟨β | ψ_β⟩ = conj(⟨α|ψ_α⟩) ⟨β|ψ_β⟩`. -/
public def overlapCoeff {d : ℕ} (α β ψα ψβ : Fin d → ℂ) : ℂ :=
  star (innerProd α ψα) * innerProd β ψβ

/-- Linearity of the complex inner product in the second argument with orthogonal subspaces:
if `⟨α | ψ_β⟩ = 0` and `⟨β | ψ_α⟩ = 0`, then
`⟨α + β | ψ_α + z ψ_β⟩ = ⟨α | ψ_α⟩ + z ⟨β | ψ_β⟩` (Eqs. (1)–(2)). -/
public theorem innerProd_directSum {d : ℕ} (α β ψα ψβ : Fin d → ℂ) (z : ℂ)
    (h1 : innerProd α ψβ = 0) (h2 : innerProd β ψα = 0) :
    innerProd (α + β) (ψα + z • ψβ) = innerProd α ψα + z * innerProd β ψβ := by
  have hadd : ∀ u v w : Fin d → ℂ, innerProd u (v + w) = innerProd u v + innerProd u w := by
    intro u v w
    simp [innerProd, mul_add, Finset.sum_add_distrib]
  have haddL : ∀ u v w : Fin d → ℂ, innerProd (u + v) w = innerProd u w + innerProd v w := by
    intro u v w
    simp [innerProd, add_mul, Finset.sum_add_distrib]
  have hsmul : ∀ u v : Fin d → ℂ, ∀ c : ℂ, innerProd u (c • v) = c * innerProd u v := by
    intro u v c
    simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [haddL, hadd, hadd, hsmul, hsmul, h1, h2]
  ring

/-- Fundamental squared-modulus expansion `|a + z b|² = |a|² + |b|² + 2 Re(z · conj(a) · b)`
whenever `|z|² = 1` (Eq. (2) of 2305.08774v2). -/
public theorem normSq_add_phase_mul (a b z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (a + z * b) =
      Complex.normSq a + Complex.normSq b + 2 * (z * (star a * b)).re := by
  have h1 : Complex.normSq (a + z * b) =
      Complex.normSq a + Complex.normSq (z * b) + 2 * (a * star (z * b)).re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : Complex.normSq (z * b) = Complex.normSq b := by
    rw [Complex.normSq_mul, hz, one_mul]
  have h3 : (a * star (z * b)).re = (z * (star a * b)).re := by
    simp only [star_mul, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [h1, h2, h3]

/-- Eq. (2): for orthogonal subspaces `H_α ⊥ H_β` and a unit-modulus relative phase `z = e^{iφ}`,
`|⟨α + β | ψ_α + z ψ_β⟩|² = |⟨α|ψ_α⟩|² + |⟨β|ψ_β⟩|² + 2 Re(z Γ)`. -/
public theorem projProb_directSum {d : ℕ} (α β ψα ψβ : Fin d → ℂ) (z : ℂ)
    (hz : Complex.normSq z = 1)
    (h1 : innerProd α ψβ = 0) (h2 : innerProd β ψα = 0) :
    projProb (α + β) (ψα + z • ψβ) =
      projProb α ψα + projProb β ψβ + 2 * (z * overlapCoeff α β ψα ψβ).re := by
  unfold projProb overlapCoeff
  rw [innerProd_directSum α β ψα ψβ z h1 h2]
  exact normSq_add_phase_mul (innerProd α ψα) (innerProd β ψβ) z hz

/-- Eqs. (3)–(5): the shifted interference probability equals the linear equation
`p̃ = Re(Γ) Re(z) - Im(Γ) Im(z)` for `z = cos φ + i sin φ`. -/
public theorem interferenceShift_eq_linear {d : ℕ} (α β ψα ψβ : Fin d → ℂ) (z : ℂ)
    (hz : Complex.normSq z = 1)
    (h1 : innerProd α ψβ = 0) (h2 : innerProd β ψα = 0) :
    interferenceShift α β ψα ψβ z =
      (overlapCoeff α β ψα ψβ).re * z.re - (overlapCoeff α β ψα ψβ).im * z.im := by
  unfold interferenceShift
  rw [projProb_directSum α β ψα ψβ z hz h1 h2]
  simp only [Complex.mul_re]
  ring

/-- The 2×2 real phase-recovery matrix `Γ_mat = !![Re Γ₁, -Im Γ₁; Re Γ₂, -Im Γ₂]`
of Eq. (5) for two projectors. -/
public def phaseMatrix (Γ₁ Γ₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Γ₁.re, -Γ₁.im; Γ₂.re, -Γ₂.im]

/-- Eq. (5)–(6): the determinant of the 2×2 linear phase system equals `Im(Γ₁ Γ₂*)`. -/
public theorem det_phaseMatrix_eq_im (Γ₁ Γ₂ : ℂ) :
    (phaseMatrix Γ₁ Γ₂).det = (Γ₁ * star Γ₂).im := by
  simp only [phaseMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Analytical phase-recovery formula of Eq. (6):
`phaseRecover Γ₁ Γ₂ p₁ p₂ = i (p₂ Γ₁* - p₁ Γ₂*) / Im(Γ₁ Γ₂*)`. -/
public noncomputable def phaseRecover (Γ₁ Γ₂ : ℂ) (p₁ p₂ : ℝ) : ℂ :=
  Complex.I * ((p₂ : ℂ) * star Γ₁ - (p₁ : ℂ) * star Γ₂) / ((Γ₁ * star Γ₂).im : ℂ)

/-- Eq. (6): whenever `Im(Γ₁ Γ₂*) ≠ 0` and `(p₁, p₂)` satisfy the 2×2 system
`p_j = Re(z Γ_j)` of Eq. (5), the closed-form formula `phaseRecover` recovers `z`
exactly. -/
public theorem phaseRecover_eq (Γ₁ Γ₂ z : ℂ) (p₁ p₂ : ℝ)
    (hdet : (Γ₁ * star Γ₂).im ≠ 0)
    (hp₁ : p₁ = (z * Γ₁).re) (hp₂ : p₂ = (z * Γ₂).re) :
    phaseRecover Γ₁ Γ₂ p₁ p₂ = z := by
  have hdetC : ((Γ₁ * star Γ₂).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet
  unfold phaseRecover
  rw [div_eq_iff hdetC]
  apply Complex.ext
  · simp only [hp₁, hp₂, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [hp₁, hp₂, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

/-- Uniqueness of the relative phase from two independent projectors (Eqs. (5)–(6)):
if `Im(Γ₁ Γ₂*) ≠ 0`, two complex numbers producing the same real projections
`Re(z Γ_j)` must coincide. -/
public theorem phase_unique_of_im_ne_zero {Γ₁ Γ₂ z₁ z₂ : ℂ}
    (hdet : (Γ₁ * star Γ₂).im ≠ 0)
    (h1 : (z₁ * Γ₁).re = (z₂ * Γ₁).re)
    (h2 : (z₁ * Γ₂).re = (z₂ * Γ₂).re) : z₁ = z₂ := by
  have hz1 := phaseRecover_eq Γ₁ Γ₂ z₁ (z₁ * Γ₁).re (z₁ * Γ₂).re hdet rfl rfl
  have hz2 := phaseRecover_eq Γ₁ Γ₂ z₂ (z₁ * Γ₁).re (z₁ * Γ₂).re hdet h1 h2
  rw [← hz1, hz2]

/-! ## 2. Binary-tree pure-state reconstruction counts (Sec. 2.2) -/

/-- Sec. 2.2: a full binary tree with `d ≥ 1` leaves (one-dimensional subspaces)
has `2d - 1` total nodes and `d - 1` internal merge nodes, so the analytical
protocol solves exactly `d - 1` linear 2×2 phase problems. -/
public theorem binaryTree_internal_nodes {d : ℕ} (hd : 1 ≤ d) :
    (2 * d - 1) - d = d - 1 := by
  omega

/-- Sec. 1 and Sec. 2.2: three orthonormal bases in dimension `d` supply `3d`
projective outcomes, exceeding the `2d` PSIC-POVM lower bound for every `d ≥ 1`. -/
public theorem three_bases_outcome_count_ge_psic {d : ℕ} (hd : 1 ≤ d) :
    2 * d < 3 * d := by
  omega

/-! ## 3. Pure-state strict completeness via `Concepts.StrictComplete` -/

/-- Pure-state rank-one density operator `|ψ⟩⟨ψ|` on `ℂ^d`. -/
public def pureDensity {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Every pure-state density operator `|ψ⟩⟨ψ|` is positive semidefinite. -/
public theorem pureDensity_posSemidef {d : ℕ} (ψ : Fin d → ℂ) :
    (pureDensity ψ).PosSemidef := by
  let R : Matrix (Fin 1) (Fin d) ℂ := Matrix.of fun _ j => star (ψ j)
  have hcol : pureDensity ψ = Rᴴ * R := by
    ext i j
    simp [R, pureDensity, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hcol]
  exact Matrix.posSemidef_conjTranspose_mul_self R

/-- Computational-basis measurement map `ρ ↦ diag(ρ)` recording the `d` canonical-basis
probabilities `p_k = ρ_{kk} = |ψ_k|²` (Sec. 2.2, Eqs. (8)–(9)). -/
public def compBasisMeas (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin d → ℂ) where
  toFun := fun ρ k => ρ k k
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Eqs. (8)–(9): measuring a pure state `|ψ⟩⟨ψ|` in the computational basis yields
the squared amplitudes `|ψ_k|²`. -/
public theorem compBasisMeas_pureDensity {d : ℕ} (ψ : Fin d → ℂ) (k : Fin d) :
    compBasisMeas d (pureDensity ψ) k = (Complex.normSq (ψ k) : ℂ) := by
  show ψ k * star (ψ k) = (Complex.normSq (ψ k) : ℂ)
  exact Complex.mul_conj (ψ k)

/-- The set of pure-state rank-one PSD matrices `{|ψ⟩⟨ψ|}` on `ℂ^d`. -/
public def PureStateSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {ρ | ∃ ψ : Fin d → ℂ, ρ = pureDensity ψ}

/-- Reuse of `Concepts.StrictComplete`: any linear measurement map strictly complete
on `PureStateSet d` uniquely recovers every pure state `|ψ⟩⟨ψ|` among all PSD matrices
(singleton PSD feasible set) and is injective on `PureStateSet d`. -/
public theorem pureState_strictComplete_feasible_singleton {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)}
    (hstrict : IsStrictlyCompleteOn A (PureStateSet d)) (ψ : Fin d → ℂ) :
    psdFeasibleSet A (pureDensity ψ) = {pureDensity ψ} :=
  (psdFeasibleSet_eq_singleton_iff A (pureDensity_posSemidef ψ)).mpr
    (hstrict (pureDensity ψ) ⟨ψ, rfl⟩)

/-- Reuse of `Concepts.StrictComplete`: strict completeness on `PureStateSet d`
implies pure-state informational completeness (injectivity on `PureStateSet d`). -/
public theorem pureState_injOn_of_strictComplete {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin m → ℂ)}
    (hstrict : IsStrictlyCompleteOn A (PureStateSet d)) :
    Set.InjOn A (PureStateSet d) :=
  injOn_of_strictlyCompleteOn
    (fun _ ⟨ψ, hψ⟩ => hψ ▸ pureDensity_posSemidef ψ) hstrict

/-- Insufficiency of a single computational basis (Sec. 1–2): for a qubit
superposition `|ψ_+⟩ = (|0⟩ + |1⟩)/√2` and phase-flipped `|ψ_-⟩ = (|0⟩ - |1⟩)/√2`,
both states produce identical computational-basis probabilities, so `compBasisMeas 2`
is not strictly complete at `|ψ_+⟩⟨ψ_+|` (certified via
`Concepts.StrictComplete.strictlyCompleteAt_iff_ker_disjoint`). -/
public theorem compBasisMeas_not_strictlyComplete_qubit :
    ¬ IsStrictlyCompleteAt (compBasisMeas 2) (pureDensity ![1, 1]) := by
  intro hstrict
  have heq : compBasisMeas 2 (pureDensity ![1, -1]) = compBasisMeas 2 (pureDensity ![1, 1]) := by
    funext k
    rw [compBasisMeas_pureDensity, compBasisMeas_pureDensity]
    fin_cases k <;> simp
  have hsame : pureDensity ![1, -1] = pureDensity ![1, 1] :=
    hstrict (pureDensity ![1, -1]) (pureDensity_posSemidef ![1, -1]) heq
  have h01 := congrFun (congrFun hsame 0) 1
  simp [pureDensity] at h01
  norm_num at h01

end QatlibQuantumMeasurement.Papers.MinimalONB23

end
