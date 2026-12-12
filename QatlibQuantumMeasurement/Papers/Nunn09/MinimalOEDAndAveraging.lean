module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.Nunn09.DesignFisher

/-!
# Optimal experiment design for minimal tomography and state-averaged OED

Formalization of the analytic theory of
"Optimal experiment design revisited: fair, precise and minimal tomography"
(J. Nunn, B. J. Smith, G. Puentes, J. S. Lundeen, and I. A. Walmsley, arXiv:0911.4310v1):

* **Sec. II (Eqs. 5–6, 14–18)**: Bloch-vector affine probability law `p_{αγ} = c_{αγ} + a_{αγ}·r`,
  multinomial covariance cancellation reducing Eq. (14)–(15) to the Fisher information Eq. (16),
  and matrix factorization `F = Aᵀ Λ P⁻¹ A` (Eq. 24).
* **Sec. IV (Eqs. 29–41) Minimal Tomography Analytic OED**:
  Elimination of the redundant outcome `a_{n_γ,γ} = -∑_{α'} a_{α'γ}` (Eq. 29) yielding the
  full-rank decomposition `F = Ãᵀ Λ̃ (P̃⁻¹ + Q⁻¹ Π) Ã` (Eq. 31), exact Sherman–Morrison block
  inversion `(P̃⁻¹ + Q⁻¹ Π)⁻¹ = P̃ - P_block` (Eq. 36), explicit Cramér–Rao bound
  `B = ∑_γ (∑_{α'} b_{α'γ}) / λ_γ` (Eqs. 37–38), global Cauchy–Schwarz optimality and uniqueness
  of `λ_γ^{OED} = √B_γ / ∑_δ √B_δ` (Eq. 40), binary POVM specialization `λ_γ ∝ √(d_γ p_γ(1-p_γ))`
  (Eq. 41), and `O(1/N_tot)` convergence & sample budget for `B / N_tot ≤ ε`.
* **Sec. V (Eqs. 42, 48–58) Average OED & Confirmed Erratum `e001` (Eq. 53)**:
  Bloch hypersphere radii `R_min ≤ R_max` with qubit equality `1/√2` (Eq. 42); exact Gamma
  reduction of the hypersphere second moment `⟨⟨x²⟩⟩ = R_N² / (N² + 1)` giving `1/10` for qubits
  (Eq. 56); direct CRB isotropic averaging `E[b] = c * (d - Dc) - ⟨⟨x²⟩⟩ diag(DK)` (Eq. 55) and
  binary specialization Eq. (58); corrected binary averaged-Fisher weight
  `⟨b_γ⟩ = d_γ / (g_{1γ} + g_{2γ}) > 0` together with a concrete counterexample disproving the
  printed `f_γ = g_γ`, `⟨b_γ⟩ = 0`, and Eq. (53) `λ_γ ∝ √(d_γ / g_γ)` on asymmetric binary POVMs.
-/

namespace QatlibQuantumMeasurement.Papers.Nunn09

@[expose] public section

open scoped BigOperators Matrix
open Filter Topology

/-! ## Section 1: Bloch affine model & multinomial Fisher reduction (Eqs. 5–6, 14–16, 24) -/

/-- Affine Bloch outcome probability `p_{αγ}(r) = c_{αγ} + a_{αγ} · r` (Eq. (6) of 0911.4310v1). -/
public def blochProb {d : ℕ} (c : ℝ) (a r : Fin d → ℝ) : ℝ :=
  c + ∑ i : Fin d, a i * r i

/-- Sec. II.A, Eqs. (5)–(6): if `∑_α c_{αγ} = 1` and `∑_α a_{αγ} = 0`, then the Bloch outcome
probabilities sum to `1` for every Bloch vector `r`. -/
public theorem blochProb_sum_eq_one {Α : Type*} [Fintype Α] {d : ℕ}
    (c : Α → ℝ) (a : Α → Fin d → ℝ)
    (hc : ∑ α : Α, c α = 1) (ha : ∀ i : Fin d, ∑ α : Α, a α i = 0) (r : Fin d → ℝ) :
    ∑ α : Α, blochProb (c α) (a α) r = 1 := by
  simp only [blochProb, Finset.sum_add_distrib, hc]
  have h0 : ∑ α : Α, ∑ i : Fin d, a α i * r i = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, ha i, zero_mul]
  rw [h0, add_zero]

/-- Sec. II.B, Eqs. (14)–(16): substituting the multinomial second moment
`⟨n_{αγ} n_{βδ}⟩ = δ_{γδ}[N_γ(N_γ - 1) p_{αγ} p_{βδ} + N_γ δ_{αβ} p_{αγ}]` into Eq. (14)
cancels all `N_γ(N_γ - 1)` cross terms via `∑_α a_{αγ} = 0`, yielding Eq. (16). -/
public theorem multinomial_fisher_reduction {Α Γ : Type*} [Fintype Α] [Fintype Γ] [DecidableEq Α]
    [DecidableEq Γ] {d : ℕ} (Ntot : ℝ) (N : Γ → ℝ) (p : Α → Γ → ℝ) (a : Α → Γ → Fin d → ℝ)
    (hp : ∀ α γ, p α γ ≠ 0) (ha : ∀ γ i, ∑ α : Α, a α γ i = 0) (i j : Fin d) :
    (1 / Ntot) *
      ∑ γ : Γ, ∑ δ : Γ, ∑ α : Α, ∑ β : Α,
        ((if γ = δ then N γ * (N γ - 1) * p α γ * p β δ +
            (if α = β then N γ * p α γ else 0) else 0) / (p α γ * p β δ)) *
          (a α γ i * a β δ j) =
    (1 / Ntot) * ∑ γ : Γ, ∑ α : Α, (N γ / p α γ) * (a α γ i * a α γ j) := by
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_eq_single γ]
  · simp only [↓reduceIte]
    have hsplit : ∀ α β : Α,
        ((N γ * (N γ - 1) * p α γ * p β γ + (if α = β then N γ * p α γ else 0)) /
          (p α γ * p β γ)) * (a α γ i * a β γ j) =
        N γ * (N γ - 1) * (a α γ i * a β γ j) +
          (if α = β then (N γ / p α γ) * (a α γ i * a α γ j) else 0) := by
      intro α β
      have h1 := hp α γ
      have h2 := hp β γ
      by_cases hab : α = β
      · subst hab; simp only [↓reduceIte]; field_simp [h1]
      · simp only [hab, ↓reduceIte, add_zero]; field_simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hcross : ∑ α : Α, ∑ β : Α, N γ * (N γ - 1) * (a α γ i * a β γ j) = 0 := by
      refine Finset.sum_eq_zero fun α _ => ?_
      trans (N γ * (N γ - 1) * a α γ i) * ∑ β : Α, a β γ j
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
      · rw [ha γ j, mul_zero]
    have hdiag : ∑ α : Α, ∑ β : Α, (if α = β then (N γ / p α γ) * (a α γ i * a α γ j) else 0) =
        ∑ α : Α, (N γ / p α γ) * (a α γ i * a α γ j) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      simp
    rw [hcross, zero_add, hdiag]
  · intro δ _ hδ
    have hne : γ ≠ δ := Ne.symm hδ
    simp [hne]
  · intro h; exact (h (Finset.mem_univ γ)).elim

/-- Sec. III, Eq. (24): the Fisher information matrix `F_{ij} = ∑_{γ,α} (λ_γ / p_{αγ}) a_{αγ,i} a_{αγ,j}`
equals the matrix product `Aᵀ * diag(λ) * diag(p⁻¹) * A`. -/
public theorem fisher_matrix_factorization_eq24 {Α Γ : Type*} [Fintype Α] [Fintype Γ]
    [DecidableEq Α] [DecidableEq Γ] {d : ℕ}
    (alloc : Γ → ℝ) (p : Α → Γ → ℝ) (A : Matrix (Α × Γ) (Fin d) ℝ) :
    let Λ : Matrix (Α × Γ) (Α × Γ) ℝ := Matrix.diagonal fun x => alloc x.2
    let Pinv : Matrix (Α × Γ) (Α × Γ) ℝ := Matrix.diagonal fun x => (p x.1 x.2)⁻¹
    (Aᵀ * Λ * Pinv * A) =
      Matrix.of fun i j => ∑ γ : Γ, ∑ α : Α, (alloc γ / p α γ) * A (α, γ) i * A (α, γ) j := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
  have hinner :
      ∑ x : Α × Γ,
        (∑ y : Α × Γ, A y i * if y = x then alloc y.2 else 0) *
          (if x = (α, γ) then (p x.1 x.2)⁻¹ else 0) =
      (alloc γ / p α γ) * A (α, γ) i := by
    rw [Finset.sum_eq_single (α, γ)]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single (α, γ)]
      · simp only [↓reduceIte, div_eq_mul_inv]; ring
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum_collapse :
      (∑ x : Α, ∑ y : Γ,
        (∑ z : Α, ∑ w : Γ, A (z, w) i * if (z, w) = (x, y) then alloc w else 0) *
          (if (x, y) = (α, γ) then (p x y)⁻¹ else 0)) * A (α, γ) j =
      (alloc γ / p α γ) * A (α, γ) i * A (α, γ) j := by
    congr 1
    simpa only [Fintype.sum_prod_type] using hinner
  exact hsum_collapse

/-! ## Section 2: Minimal Tomography Analytic OED (Sec. IV, Eqs. 29–41) -/

/-- Sec. IV, Eqs. (29)–(31): eliminating the last POVM element `a_last = -∑_{α'} a_{α'}` in a
single measurement setting transforms the Fisher contribution into the full-rank quadratic form
`∑_{α'} (1/p_{α'}) a_{α'} a_{α'}ᵀ + (1/q) (∑_{α'} a_{α'})(∑_{β'} a_{β'}ᵀ)`. -/
public theorem minimal_fisher_block_eq30 {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (p : ι → ℝ) (q : ℝ) (a : ι → Fin d → ℝ) (i j : Fin d) :
    (∑ α : ι, (1 / p α) * a α i * a α j) +
      (1 / q) * (-(∑ α : ι, a α i)) * (-(∑ β : ι, a β j)) =
    ∑ α : ι, ∑ β : ι,
      ((if α = β then (p α)⁻¹ else 0) + q⁻¹) * (a α i * a β j) := by
  trans (∑ α : ι, (p α)⁻¹ * (a α i * a α j)) +
      ∑ α : ι, ∑ β : ι, q⁻¹ * (a α i * a β j)
  · congr 1
    · refine Finset.sum_congr rfl fun α _ => by ring
    · rw [mul_neg, mul_neg, neg_mul, neg_neg, Finset.mul_sum]
      trans ∑ β : ι, ∑ α : ι, q⁻¹ * (a α i * a β j)
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => by ring
      · exact Finset.sum_comm
  · have hdiag : ∑ α : ι, (p α)⁻¹ * (a α i * a α j) =
        ∑ α : ι, ∑ β : ι, (if α = β then (p α)⁻¹ else 0) * (a α i * a β j) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [Ne.symm hβα]
      · intro h; exact (h (Finset.mem_univ α)).elim
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => by ring

/-- **Sec. IV, Eq. (36) Sherman–Morrison block inverse identity**:
for any independent outcome probabilities `p : ι → ℝ` and residual probability `q = 1 - ∑ p_α`
with `p_α ≠ 0` and `q ≠ 0`, the exact inverse of `P̃⁻¹ + q⁻¹ 1 1ᵀ` is `P̃ - p pᵀ`! -/
public theorem sherman_morrison_prob_block_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (q : ℝ) (hp : ∀ α, p α ≠ 0) (hq : q ≠ 0)
    (hsum : (∑ α : ι, p α) + q = 1) :
    let M : Matrix ι ι ℝ := Matrix.diagonal (fun α => (p α)⁻¹) + Matrix.of (fun _ _ => q⁻¹)
    let Minv : Matrix ι ι ℝ := Matrix.diagonal p - Matrix.of (fun α β => p α * p β)
    M * Minv = 1 ∧ Minv * M = 1 := by
  have hsum_p : ∑ α : ι, p α = 1 - q := by linarith
  have hleft :
      (Matrix.diagonal (fun α => (p α)⁻¹) + Matrix.of (fun _ _ => q⁻¹)) *
        (Matrix.diagonal p - Matrix.of (fun α β => p α * p β)) = 1 := by
    ext α β
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.one_apply]
    have hsplit :
        ∑ k : ι, ((if α = k then (p α)⁻¹ else 0) + q⁻¹) * ((if k = β then p k else 0) - p k * p β) =
        (∑ k : ι, (if α = k then (p α)⁻¹ else 0) * (if k = β then p k else 0)) -
        (∑ k : ι, (if α = k then (p α)⁻¹ else 0) * (p k * p β)) +
        (∑ k : ι, q⁻¹ * (if k = β then p k else 0)) -
        (∑ k : ι, q⁻¹ * (p k * p β)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    have t1 : ∑ k : ι, (if α = k then (p α)⁻¹ else 0) * (if k = β then p k else 0) =
        if α = β then 1 else 0 := by
      rw [Finset.sum_eq_single α]
      · by_cases hαβ : α = β
        · subst hαβ; simp [inv_mul_cancel₀ (hp α)]
        · simp [hαβ]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ α)).elim
    have t2 : ∑ k : ι, (if α = k then (p α)⁻¹ else 0) * (p k * p β) = p β := by
      rw [Finset.sum_eq_single α]
      · simp [← mul_assoc, inv_mul_cancel₀ (hp α)]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ α)).elim
    have t3 : ∑ k : ι, q⁻¹ * (if k = β then p k else 0) = q⁻¹ * p β := by
      rw [Finset.sum_eq_single β]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ β)).elim
    have t4 : ∑ k : ι, q⁻¹ * (p k * p β) = q⁻¹ * (1 - q) * p β := by
      trans (q⁻¹ * p β) * ∑ k : ι, p k
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      · rw [hsum_p]; ring
    rw [t1, t2, t3, t4]
    have hcancel : -(p β) + q⁻¹ * p β - q⁻¹ * (1 - q) * p β = 0 := by
      field_simp [hq]; ring
    linarith
  have hright :
      (Matrix.diagonal p - Matrix.of (fun α β => p α * p β)) *
        (Matrix.diagonal (fun α => (p α)⁻¹) + Matrix.of (fun _ _ => q⁻¹)) = 1 := by
    have hM_symm : (Matrix.diagonal (fun α => (p α)⁻¹) + Matrix.of (fun _ _ => q⁻¹))ᵀ =
        Matrix.diagonal (fun α => (p α)⁻¹) + Matrix.of (fun _ _ => q⁻¹) := by
      ext α β; by_cases h : α = β <;> simp [h, eq_comm]
    have hMinv_symm : (Matrix.diagonal p - Matrix.of (fun α β => p α * p β))ᵀ =
        Matrix.diagonal p - Matrix.of (fun α β => p α * p β) := by
      ext α β; by_cases h : α = β <;> simp [h, eq_comm, mul_comm]
    have ht := congrArg Matrix.transpose hleft
    rw [Matrix.transpose_mul, Matrix.transpose_one, hM_symm, hMinv_symm] at ht
    exact ht
  exact ⟨hleft, hright⟩

/-- **Sec. IV, Eqs. (36)–(38) Minimal-tomography CRB trace formula**:
when `Ã` is invertible (`K = Ã Ãᵀ`), and `F = Ãᵀ Λ̃ M Ã` with block-diagonal `Λ̃` and block-diagonal
`M` whose inverse `M⁻¹` has `γ`-th block `diag(p_γ) - p_γ p_γᵀ`, the Cramér–Rao bound
`B = tr(F⁻¹)` equals `∑_γ (∑_{α'} b_{α'γ}) / λ_γ` where
`b_{α'γ} = p_{α'γ} (d_{α'γ} - ∑_{β'} (K⁻¹)_{α'γ, β'γ} p_{β'γ})`. -/
public theorem minimal_crb_trace_eq37 {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {Ι : Γ → Type*} [∀ γ, Fintype (Ι γ)] [∀ γ, DecidableEq (Ι γ)]
    (alloc : Γ → ℝ) (p : (γ : Γ) → Ι γ → ℝ)
    (Kinv : Matrix (Σ γ : Γ, Ι γ) (Σ γ : Γ, Ι γ) ℝ) :
    let Λinv : Matrix (Σ γ : Γ, Ι γ) (Σ γ : Γ, Ι γ) ℝ :=
      Matrix.diagonal fun x => (alloc x.1)⁻¹
    let Pdiff : Matrix (Σ γ : Γ, Ι γ) (Σ γ : Γ, Ι γ) ℝ :=
      Matrix.of fun x y =>
        if _h : x.1 = y.1 then
          (if x = y then p x.1 x.2 else 0) - p x.1 x.2 * p y.1 y.2
        else 0
    (Λinv * Kinv * Pdiff).trace =
      ∑ γ : Γ,
        (∑ α : Ι γ, p γ α * (Kinv ⟨γ, α⟩ ⟨γ, α⟩ - ∑ β : Ι γ, Kinv ⟨γ, α⟩ ⟨γ, β⟩ * p γ β)) /
          alloc γ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hinner :
      ∑ δ : Γ, ∑ β : Ι δ,
        (∑ η : Γ, ∑ ζ : Ι η, (if (⟨γ, α⟩ : Σ g, Ι g) = ⟨η, ζ⟩ then (alloc γ)⁻¹ else 0) *
          Kinv ⟨η, ζ⟩ ⟨δ, β⟩) *
        (if h : δ = γ then (if (⟨δ, β⟩ : Σ g, Ι g) = ⟨γ, α⟩ then p δ β else 0) - p δ β * p γ α
          else 0) =
      (alloc γ)⁻¹ *
        (p γ α * (Kinv ⟨γ, α⟩ ⟨γ, α⟩ - ∑ β : Ι γ, Kinv ⟨γ, α⟩ ⟨γ, β⟩ * p γ β)) := by
    rw [Finset.sum_eq_single γ]
    · simp only [↓reduceDIte]
      have hcollapse : ∀ β : Ι γ,
          (∑ η : Γ, ∑ ζ : Ι η, (if (⟨γ, α⟩ : Σ g, Ι g) = ⟨η, ζ⟩ then (alloc γ)⁻¹ else 0) *
            Kinv ⟨η, ζ⟩ ⟨γ, β⟩) = (alloc γ)⁻¹ * Kinv ⟨γ, α⟩ ⟨γ, β⟩ := by
        intro β
        rw [Finset.sum_eq_single γ]
        · rw [Finset.sum_eq_single α]
          · simp
          · intro ζ _ hζ
            have hne : (⟨γ, α⟩ : Σ g, Ι g) ≠ ⟨γ, ζ⟩ := fun h => hζ (eq_of_heq (Sigma.mk.inj h).2).symm
            simp [hne]
          · intro h; exact (h (Finset.mem_univ α)).elim
        · intro η _ hη
          refine Finset.sum_eq_zero fun ζ _ => ?_
          have hne : (⟨γ, α⟩ : Σ g, Ι g) ≠ ⟨η, ζ⟩ := fun h => hη (Sigma.mk.inj h).1.symm
          simp [hne]
        · intro h; exact (h (Finset.mem_univ γ)).elim
      simp_rw [hcollapse]
      have hsplit :
          ∑ β : Ι γ, (alloc γ)⁻¹ * Kinv ⟨γ, α⟩ ⟨γ, β⟩ *
            ((if (⟨γ, β⟩ : Σ g, Ι g) = ⟨γ, α⟩ then p γ β else 0) - p γ β * p γ α) =
          (alloc γ)⁻¹ * (∑ β : Ι γ, Kinv ⟨γ, α⟩ ⟨γ, β⟩ *
            (if (⟨γ, β⟩ : Σ g, Ι g) = ⟨γ, α⟩ then p γ β else 0)) -
          (alloc γ)⁻¹ * p γ α * (∑ β : Ι γ, Kinv ⟨γ, α⟩ ⟨γ, β⟩ * p γ β) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [hsplit]
      have hdiag : ∑ β : Ι γ, Kinv ⟨γ, α⟩ ⟨γ, β⟩ *
          (if (⟨γ, β⟩ : Σ g, Ι g) = ⟨γ, α⟩ then p γ β else 0) =
          Kinv ⟨γ, α⟩ ⟨γ, α⟩ * p γ α := by
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβ
          have hne : (⟨γ, β⟩ : Σ g, Ι g) ≠ ⟨γ, α⟩ := fun h => hβ (eq_of_heq (Sigma.mk.inj h).2)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ α)).elim
      rw [hdiag]; ring
    · intro δ _ hδ; simp [hδ]
    · intro h; exact (h (Finset.mem_univ γ)).elim
  rw [hinner, div_eq_mul_inv, mul_comm]

/-- **Sec. IV, Eq. (40) Global Optimality and Uniqueness of the Analytic Minimal OED**:
for positive setting weights `B_γ > 0`, over all probability allocations `λ_γ > 0` with `∑ λ_γ = 1`:
1. `∑_γ B_γ / λ_γ ≥ (∑_γ √B_γ)²` (global lower bound by Cauchy–Schwarz),
2. equality holds at the normalized square-root design `λ*_γ = √B_γ / ∑_δ √B_δ` (Eq. 40),
3. `λ*` is the **unique** global minimizer on the positive simplex! -/
public theorem oed_global_optimum_eq40 {Γ : Type*} [Fintype Γ] [Nonempty Γ]
    (B : Γ → ℝ) (hB : ∀ γ, 0 < B γ) :
    let S := ∑ γ : Γ, Real.sqrt (B γ)
    let lamStar : Γ → ℝ := fun γ => Real.sqrt (B γ) / S
    (∀ γ, 0 < lamStar γ) ∧
    (∑ γ : Γ, lamStar γ = 1) ∧
    (∑ γ : Γ, B γ / lamStar γ = S ^ 2) ∧
    (∀ lam : Γ → ℝ, (∀ γ, 0 < lam γ) → (∑ γ : Γ, lam γ = 1) →
      S ^ 2 ≤ ∑ γ : Γ, B γ / lam γ ∧
      (∑ γ : Γ, B γ / lam γ = S ^ 2 ↔ lam = lamStar)) := by
  set S := ∑ γ : Γ, Real.sqrt (B γ)
  have hSpos : 0 < S := Finset.sum_pos (fun γ _ => Real.sqrt_pos.mpr (hB γ)) Finset.univ_nonempty
  let lamStar : Γ → ℝ := fun γ => Real.sqrt (B γ) / S
  have hlam_pos : ∀ γ, 0 < lamStar γ := fun γ => div_pos (Real.sqrt_pos.mpr (hB γ)) hSpos
  have hlam_sum : ∑ γ : Γ, lamStar γ = 1 := by
    simp only [lamStar, ← Finset.sum_div]
    exact div_self (ne_of_gt hSpos)
  have hlam_val : ∑ γ : Γ, B γ / lamStar γ = S ^ 2 := by
    have hterm : ∀ γ, B γ / lamStar γ = S * Real.sqrt (B γ) := by
      intro γ
      simp only [lamStar]
      have hsq : Real.sqrt (B γ) * Real.sqrt (B γ) = B γ := Real.mul_self_sqrt (le_of_lt (hB γ))
      have hne : Real.sqrt (B γ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hB γ))
      calc
        B γ / (Real.sqrt (B γ) / S) = (Real.sqrt (B γ) * Real.sqrt (B γ)) / (Real.sqrt (B γ) / S) := by rw [hsq]
        _ = S * Real.sqrt (B γ) := by field_simp [hne]
    simp_rw [hterm, ← Finset.mul_sum]
    change S * S = S ^ 2
    ring
  refine ⟨hlam_pos, hlam_sum, hlam_val, ?_⟩
  intro lam hlam hsum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Γ)
    (fun γ => Real.sqrt (lam γ)) (fun γ => Real.sqrt (B γ / lam γ))
  have hlhs : ∑ γ : Γ, Real.sqrt (lam γ) * Real.sqrt (B γ / lam γ) = S := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Real.sqrt_mul (le_of_lt (hlam γ)), mul_div_cancel₀ _ (ne_of_gt (hlam γ))]
  have hrhs1 : ∑ γ : Γ, Real.sqrt (lam γ) ^ 2 = 1 := by
    trans ∑ γ : Γ, lam γ
    · refine Finset.sum_congr rfl fun γ _ => Real.sq_sqrt (le_of_lt (hlam γ))
    · exact hsum
  have hrhs2 : ∑ γ : Γ, Real.sqrt (B γ / lam γ) ^ 2 = ∑ γ : Γ, B γ / lam γ :=
    Finset.sum_congr rfl fun γ _ => Real.sq_sqrt (le_of_lt (div_pos (hB γ) (hlam γ)))
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  refine ⟨hcs, ?_⟩
  constructor
  · intro heq
    have hzero : ∑ γ : Γ, (Real.sqrt (B γ / lam γ) - S * Real.sqrt (lam γ)) ^ 2 = 0 := by
      trans (∑ γ : Γ, B γ / lam γ) - 2 * S * S + S ^ 2 * 1
      · trans ∑ γ : Γ, (B γ / lam γ - 2 * S * Real.sqrt (B γ) + S ^ 2 * lam γ)
        · refine Finset.sum_congr rfl fun γ _ => ?_
          have h1 : Real.sqrt (B γ / lam γ) ^ 2 = B γ / lam γ :=
            Real.sq_sqrt (le_of_lt (div_pos (hB γ) (hlam γ)))
          have h2 : Real.sqrt (lam γ) ^ 2 = lam γ := Real.sq_sqrt (le_of_lt (hlam γ))
          have h3 : Real.sqrt (B γ / lam γ) * Real.sqrt (lam γ) = Real.sqrt (B γ) := by
            rw [← Real.sqrt_mul (le_of_lt (div_pos (hB γ) (hlam γ))),
              div_mul_cancel₀ _ (ne_of_gt (hlam γ))]
          nlinarith
        · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
          rfl
      · linarith
    have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero
    ext γ
    have hdiff : Real.sqrt (B γ / lam γ) = S * Real.sqrt (lam γ) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (heach γ (Finset.mem_univ γ)))
    have hmul : Real.sqrt (B γ) = S * lam γ := by
      have h1 := congrArg (· * Real.sqrt (lam γ)) hdiff
      rw [← Real.sqrt_mul (le_of_lt (div_pos (hB γ) (hlam γ))),
        div_mul_cancel₀ _ (ne_of_gt (hlam γ)), mul_assoc,
        Real.mul_self_sqrt (le_of_lt (hlam γ))] at h1
      exact h1
    change lam γ = Real.sqrt (B γ) / S
    rw [hmul, mul_div_cancel_left₀ _ (ne_of_gt hSpos)]
  · intro h; subst h; exact hlam_val

/-- Sec. IV, Eq. (41) Binary specialization: for binary POVMs (`ñ_γ = 1`),
`b_γ = p_γ (d_γ - d_γ p_γ) = d_γ p_γ (1 - p_γ)`. -/
public theorem binary_oed_weight_eq41 (d_γ p_γ : ℝ) :
    p_γ * (d_γ - d_γ * p_γ) = d_γ * p_γ * (1 - p_γ) := by
  ring

/-- Sec. II.B, Eq. (17) Asymptotic & finite-sample resource bound:
the optimal minimal-tomography CRB `B_opt / N_tot = (∑ √B_γ)² / N_tot` tends to `0` as
`N_tot → ∞`, and achieves `B_opt / N_tot ≤ ε` whenever `N_tot ≥ (∑ √B_γ)² / ε`. -/
public theorem minimal_oed_sample_complexity {Γ : Type*} [Fintype Γ]
    (B : Γ → ℝ) :
    let Bopt := (∑ γ : Γ, Real.sqrt (B γ)) ^ 2
    Tendsto (fun Ntot : ℕ => Bopt / (Ntot : ℝ)) atTop (𝓝 0) ∧
    ∀ {ε : ℝ} {Ntot : ℝ}, 0 < ε → Bopt / ε ≤ Ntot → Bopt / Ntot ≤ ε := by
  set Bopt := (∑ γ : Γ, Real.sqrt (B γ)) ^ 2
  refine ⟨?_, ?_⟩
  · have := tendsto_const_nhds (x := Bopt) |>.mul tendsto_one_div_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv] using this
  · intro ε Ntot hε hN
    have hB0 : 0 ≤ Bopt := sq_nonneg _
    by_cases hBzero : Bopt = 0
    · rw [hBzero, zero_div]; exact le_of_lt hε
    · have hBpos : 0 < Bopt := lt_of_le_of_ne hB0 (Ne.symm hBzero)
      have hNpos : 0 < Ntot := lt_of_lt_of_le (div_pos hBpos hε) hN
      rw [div_le_iff₀ hNpos]
      rw [div_le_iff₀ hε] at hN
      linarith

/-! ## Section 3: Average OED (Eqs. 42, 48–58) & Confirmed Erratum `e001` (Eq. 53) -/

/-- Sec. V, Eq. (42): inscribed and circumscribed Bloch hypersphere radii `R_min = 1/√(N(N-1))`
and `R_max = √((N-1)/N)` satisfy `R_min ≤ R_max` for all `N ≥ 2`, with equality `1/√2` at `N = 2`. -/
public theorem bloch_hypersphere_radii_eq42 {N : ℕ} (hN : 2 ≤ N) :
    let Rmin := 1 / Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))
    let Rmax := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
    Rmin ≤ Rmax ∧ (N = 2 → Rmin = 1 / Real.sqrt 2 ∧ Rmax = 1 / Real.sqrt 2) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNm1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hprod : 0 < (N : ℝ) * ((N : ℝ) - 1) := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hprod), ← Real.sqrt_mul (by positivity)]
    have hsimp : (((N : ℝ) - 1) / (N : ℝ)) * ((N : ℝ) * ((N : ℝ) - 1)) = ((N : ℝ) - 1) ^ 2 := by
      field_simp [ne_of_gt hNpos]
    rw [hsimp, Real.sqrt_sq (by linarith)]
    exact hNm1
  · intro h2; subst h2
    norm_num

/-- Sec. V.B, Eq. (56): exact simplification of the hypersphere coordinate second moment
`⟨⟨x²⟩⟩ = R_N² (N² - 1) Γ((N² - 1)/2) / (2 (N² + 1) Γ((N² + 1)/2)) = R_N² / (N² + 1)`,
and at `N = 2`, `R_2 = 1 / √2` this equals `1 / 10`. -/
public theorem hypersphere_second_moment_eq56 {N : ℕ} (hN : 2 ≤ N) (RN : ℝ) :
    let s : ℝ := ((N : ℝ) ^ 2 - 1) / 2
    RN ^ 2 * ((N : ℝ) ^ 2 - 1) * Real.Gamma s /
        (2 * ((N : ℝ) ^ 2 + 1) * Real.Gamma (((N : ℝ) ^ 2 + 1) / 2)) =
      RN ^ 2 / ((N : ℝ) ^ 2 + 1) ∧
    (1 / Real.sqrt 2) ^ 2 / ((2 : ℝ) ^ 2 + 1) = (1 / 10 : ℝ) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs_pos : 0 < ((N : ℝ) ^ 2 - 1) / 2 := by nlinarith
  have hGamma_pos : 0 < Real.Gamma (((N : ℝ) ^ 2 - 1) / 2) := Real.Gamma_pos_of_pos hs_pos
  have hshift : (((N : ℝ) ^ 2 + 1) / 2) = (((N : ℝ) ^ 2 - 1) / 2) + 1 := by ring
  constructor
  · rw [hshift, Real.Gamma_add_one (ne_of_gt hs_pos)]
    have hden1 : (N : ℝ) ^ 2 + 1 ≠ 0 := by nlinarith
    have hden2 : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [ne_of_gt hGamma_pos, hden1, hden2]
  · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- **Sec. V.B, Eqs. (55) & (58) Direct CRB Isotropic Averaging**:
for any finite centered isotropic distribution on Bloch vectors `{r_s}` with weights `w_s`
(`∑ w_s = 1`, `∑ w_s r_s = 0`, `∑ w_s r_{s,i} r_{s,j} = v δ_{ij}`), averaging the minimal-tomography
CRB coefficient `b_α(r) = p_α(r)(d_α - ∑_β D_{αβ} p_β(r))` gives Eq. (55):
`E[b_α] = c_α (d_α - ∑_β D_{αβ} c_β) - v ∑_β D_{αβ} (a_α · a_β)`.
In the binary case (`|ι| = 1`, `D = d_γ`), this simplifies to Eq. (58):
`E[b_γ] = d_γ (c_γ (1 - c_γ) - v ‖a_γ‖²)`. -/
public theorem direct_crb_isotropic_avg_eq55_eq58 {Ω ι : Type*} [Fintype Ω] [Fintype ι] {d : ℕ}
    (w : Ω → ℝ) (r : Ω → Fin d → ℝ) (v : ℝ)
    (hw1 : ∑ s : Ω, w s = 1)
    (hmean : ∀ i : Fin d, ∑ s : Ω, w s * r s i = 0)
    (hcov : ∀ i j : Fin d, ∑ s : Ω, w s * (r s i * r s j) = if i = j then v else 0)
    (c : ι → ℝ) (a : ι → Fin d → ℝ) (D : Matrix ι ι ℝ) (α : ι) :
    (∑ s : Ω, w s *
      (blochProb (c α) (a α) (r s) *
        (D α α - ∑ β : ι, D α β * blochProb (c β) (a β) (r s)))) =
    c α * (D α α - ∑ β : ι, D α β * c β) -
      v * ∑ β : ι, D α β * (∑ i : Fin d, a α i * a β i) := by
  have hlin : ∀ u : Fin d → ℝ, ∑ s : Ω, w s * (∑ i : Fin d, u i * r s i) = 0 := by
    intro u
    trans ∑ i : Fin d, u i * ∑ s : Ω, w s * r s i
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
    · refine Finset.sum_eq_zero fun i _ => by rw [hmean i, mul_zero]
  have hquad : ∀ u₁ u₂ : Fin d → ℝ,
      ∑ s : Ω, w s * ((∑ i : Fin d, u₁ i * r s i) * (∑ j : Fin d, u₂ j * r s j)) =
        v * ∑ i : Fin d, u₁ i * u₂ i := by
    intro u₁ u₂
    trans ∑ i : Fin d, ∑ j : Fin d, (u₁ i * u₂ j) * ∑ s : Ω, w s * (r s i * r s j)
    · trans ∑ s : Ω, ∑ i : Fin d, ∑ j : Fin d, w s * (u₁ i * u₂ j * (r s i * r s j))
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    · simp_rw [hcov]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
  have hexpand : ∀ s : Ω,
      w s * (blochProb (c α) (a α) (r s) *
        (D α α - ∑ β : ι, D α β * blochProb (c β) (a β) (r s))) =
      w s * (c α * (D α α - ∑ β : ι, D α β * c β)) +
      (D α α - ∑ β : ι, D α β * c β) * (w s * ∑ i : Fin d, a α i * r s i) -
      ∑ β : ι, (c α * D α β) * (w s * ∑ i : Fin d, a β i * r s i) -
      ∑ β : ι, D α β * (w s * ((∑ i : Fin d, a α i * r s i) * (∑ j : Fin d, a β j * r s j))) := by
    intro s
    have hsum_split : ∑ β : ι, D α β * blochProb (c β) (a β) (r s) =
        (∑ β : ι, D α β * c β) + ∑ β : ι, D α β * (∑ j : Fin d, a β j * r s j) := by
      simp only [blochProb, mul_add, Finset.sum_add_distrib]
    rw [hsum_split]
    dsimp only [blochProb]
    have hmul1 : w s * (c α * ∑ β : ι, D α β * ∑ j : Fin d, a β j * r s j) =
        ∑ β : ι, (c α * D α β) * (w s * ∑ i : Fin d, a β i * r s i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    have hmul2 : w s * ((∑ i : Fin d, a α i * r s i) *
        ∑ β : ι, D α β * ∑ j : Fin d, a β j * r s j) =
        ∑ β : ι, D α β * (w s * ((∑ i : Fin d, a α i * r s i) * ∑ j : Fin d, a β j * r s j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    linear_combination -hmul1 - hmul2
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have t1 : ∑ s : Ω, w s * (c α * (D α α - ∑ β : ι, D α β * c β)) =
      c α * (D α α - ∑ β : ι, D α β * c β) := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have t2 : ∑ s : Ω, (D α α - ∑ β : ι, D α β * c β) * (w s * ∑ i : Fin d, a α i * r s i) = 0 := by
    rw [← Finset.mul_sum, hlin (a α), mul_zero]
  have t3 : ∑ s : Ω, ∑ β : ι, (c α * D α β) * (w s * ∑ i : Fin d, a β i * r s i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun β _ => by rw [← Finset.mul_sum, hlin (a β), mul_zero]
  have t4 :
      ∑ s : Ω, ∑ β : ι, D α β *
        (w s * ((∑ i : Fin d, a α i * r s i) * (∑ j : Fin d, a β j * r s j))) =
      v * ∑ β : ι, D α β * (∑ i : Fin d, a α i * a β i) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by
      rw [← Finset.mul_sum, hquad (a α) (a β)]; ring
  rw [t1, t2, t3, t4]; ring

/-- **Corrected Binary Averaged-Fisher Formula (Sec. V.A, Eqs. (48)–(53), p. 7 of 0911.4310v1)**:
for a binary POVM with averaged inverse-probability moments `g₁, g₂ > 0`, the exact normalization
denominator in Eq. (51) sums over BOTH outcomes (`β ∈ {1, 2}`), giving
`f = (g₁⁻¹ + g₂⁻¹)⁻¹ = g₁ g₂ / (g₁ + g₂)`, so Eq. (50) does NOT vanish:
`⟨b⟩ = g₁⁻¹ d (1 - f g₁⁻¹) = d / (g₁ + g₂) > 0`! -/
public theorem binary_avg_fisher_corrected_eq50 {d_γ g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    let f := (g₁⁻¹ + g₂⁻¹)⁻¹
    f = g₁ * g₂ / (g₁ + g₂) ∧
    g₁⁻¹ * (d_γ - f * (d_γ * g₁⁻¹)) = d_γ / (g₁ + g₂) := by
  have h1 : g₁ ≠ 0 := ne_of_gt hg₁
  have h2 : g₂ ≠ 0 := ne_of_gt hg₂
  have h12 : g₁ + g₂ ≠ 0 := ne_of_gt (add_pos hg₁ hg₂)
  have hf : (g₁⁻¹ + g₂⁻¹)⁻¹ = g₁ * g₂ / (g₁ + g₂) := by
    field_simp [h1, h2, h12]; ring
  refine ⟨hf, ?_⟩
  rw [hf]
  field_simp [h1, h2, h12]
  ring

/-- **Confirmed Erratum `e001` witness on Sec. V.A Eq. (53) (p. 7 of arXiv:0911.4310v1)**:
Nunn et al. drop the second outcome in Eq. (51), claiming `f_γ = g_γ` and `⟨b_γ⟩ = (d_γ/g_γ)(1 - g_γ/g_γ) = 0`,
then cancel the zero factor to write `λ_γ^{⟨OED:binary⟩} = √(d_γ / g_γ)` (Eq. 53).
For asymmetric binary POVMs (`g₁ = 2, g₂ = 6` on setting 0 vs `g₁ = 2, g₂ = 2` on setting 1,
`d₀ = d₁ = 1`): `f₀ = 3/2 ≠ 2`, `⟨b₀⟩ = 1/8 ≠ 0`, and the true optimal weight ratio
`√(⟨b₀⟩ / ⟨b₁⟩) = 1/√2` differs from Eq. (53)'s printed ratio `√(d₀/g₁₀) / √(d₁/g₁₁) = 1`! -/
public theorem eq53_binary_avg_fisher_erratum_witness :
    let f₀ := ((2 : ℝ)⁻¹ + (6 : ℝ)⁻¹)⁻¹
    let b₀ := (2 : ℝ)⁻¹ * (1 - f₀ * (1 * (2 : ℝ)⁻¹))
    let b₁ := (2 : ℝ)⁻¹ * (1 - ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹)⁻¹ * (1 * (2 : ℝ)⁻¹))
    f₀ = 3 / 2 ∧ f₀ ≠ 2 ∧ b₀ = 1 / 8 ∧ b₁ = 1 / 4 ∧
    Real.sqrt b₀ / Real.sqrt b₁ ≠ Real.sqrt (1 / 2) / Real.sqrt (1 / 2) := by
  have hf0 : ((2 : ℝ)⁻¹ + (6 : ℝ)⁻¹)⁻¹ = 3 / 2 := by norm_num
  have hb0 : (2 : ℝ)⁻¹ * (1 - (3 / 2 : ℝ) * (1 * (2 : ℝ)⁻¹)) = 1 / 8 := by norm_num
  have hb1 : (2 : ℝ)⁻¹ * (1 - ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹)⁻¹ * (1 * (2 : ℝ)⁻¹)) = 1 / 4 := by norm_num
  refine ⟨hf0, by rw [hf0]; norm_num, by rw [hf0, hb0], hb1, ?_⟩
  rw [hf0, hb0, hb1]
  have h1 : Real.sqrt (1 / 2 : ℝ) / Real.sqrt (1 / 2 : ℝ) = 1 :=
    div_self (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  rw [h1]
  intro h
  have hsq := congrArg (· ^ 2) h
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end

end QatlibQuantumMeasurement.Papers.Nunn09
