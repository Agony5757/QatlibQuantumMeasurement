module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped Matrix ComplexOrder

/-!
# Quantum state tomography using successive measurements (1204.6094v1)

Algebraic core of the tomographic scheme of Kalev and Mello: Lüders backaction of
rank-one projectors, the joint sequential probability, the joint quasi-probability
`W₁₁` of Eq. (12), and the inversion formulas of Eqs. (14) and (15a) that recover the
density-matrix elements from `W₁₁`.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SuccessiveQST12

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Rank-one projectors and density matrices -/

/-- The rank-one operator `|ψ⟩⟨ψ|` determined by a vector `ψ`. -/
public def rankOne (psi : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => psi i * star (psi j)

omit [Fintype ι] [DecidableEq ι] in
/-- Eq. (4a): the eigenprojectors `P_{a_n} = |a_n⟩⟨a_n|` of an observable are
Hermitian. -/
public theorem rankOne_conjTranspose (psi : ι → ℂ) : (rankOne psi)ᴴ = rankOne psi := by
  apply Matrix.ext
  intro i j
  simp [rankOne, Matrix.conjTranspose_apply, mul_comm]

omit [DecidableEq ι] in
/-- Eq. (4a)-(4b): for a rank-one projector `tr P_{a_n} = ⟨a_n|a_n⟩`, so that a
normalized eigenvector gives a unit-trace projector. -/
public theorem rankOne_trace (psi : ι → ℂ) :
    (rankOne psi).trace = ∑ i, psi i * star (psi i) := by
  simp [Matrix.trace, rankOne]

omit [DecidableEq ι] in
/-- Eq. (4a): the idempotence relation `P_{a_n} P_{a_n} = P_{a_n}` for a normalized
rank-one projector. -/
public theorem rankOne_mul_self (psi : ι → ℂ)
    (hpsi : ∑ i, psi i * star (psi i) = 1) : rankOne psi * rankOne psi = rankOne psi := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [rankOne]
  calc
    ∑ k, psi i * star (psi k) * (psi k * star (psi j))
        = ∑ k, psi i * star (psi j) * (psi k * star (psi k)) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = psi i * star (psi j) * ∑ k, psi k * star (psi k) := by
          rw [Finset.mul_sum]
    _ = psi i * star (psi j) := by
          rw [hpsi, mul_one]

/-- A density matrix of the `d`-dimensional system: positive semidefinite with unit
trace (Hermiticity is bundled in `Matrix.PosSemidef`). -/
public def IsDensityMatrix (rho : Matrix ι ι ℂ) : Prop :=
  rho.PosSemidef ∧ rho.trace = 1

omit [DecidableEq ι] in
/-- Sec. 3: the density matrix of the system has unit trace, `tr ρ_s = 1`. -/
public theorem isDensityMatrix_trace_eq_one {rho : Matrix ι ι ℂ} (h : IsDensityMatrix rho) :
    rho.trace = 1 := h.2

/-! ## Lüders backaction and sequential probabilities -/

/-- Lüders backaction of the projector `P`: `ρ ↦ P ρ P`. -/
public def luders (P rho : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  P * rho * P

/-- Born rule in trace form: the (complex) probability of the outcome associated with
the projector `P` in the state `rho` is `tr(P ρ)`. -/
public def bornProb (rho P : Matrix ι ι ℂ) : ℂ :=
  (P * rho).trace

/-- Joint probability of the outcome of `P` followed by the outcome of `Q`, the first
measurement acting by Lüders backaction: `tr(Q P ρ P)`. -/
public def seqProb (P Q rho : Matrix ι ι ℂ) : ℂ :=
  (Q * luders P rho).trace

omit [DecidableEq ι] in
/-- Eq. (2): the sequential joint probability is the Born probability of `Q` evaluated
on the Lüders-updated state `P ρ P`. -/
public theorem seqProb_eq_bornProb (P Q rho : Matrix ι ι ℂ) :
    seqProb P Q rho = bornProb (luders P rho) Q := rfl

omit [DecidableEq ι] in
/-- Eqs. (2) and (11): cyclicity of the trace rewrites the sequential joint probability
as `tr(ρ P Q P)`. -/
public theorem seqProb_eq (P Q rho : Matrix ι ι ℂ) :
    seqProb P Q rho = (rho * (P * Q * P)).trace := by
  show (Q * (P * rho * P)).trace = (rho * (P * Q * P)).trace
  calc
    (Q * (P * rho * P)).trace = ((P * rho * P) * Q).trace := by rw [Matrix.trace_mul_comm]
    _ = ((P * rho) * (P * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = ((P * Q) * (P * rho)).trace := by rw [Matrix.trace_mul_comm]
    _ = ((P * Q * P) * rho).trace := by simp only [Matrix.mul_assoc]
    _ = (rho * (P * Q * P)).trace := by rw [Matrix.trace_mul_comm]

omit [DecidableEq ι] in
/-- Eq. (4a): Lüders backaction of a projector preserves the trace,
`tr(P ρ P) = tr(ρ P)`. -/
public theorem luders_trace (P rho : Matrix ι ι ℂ) (hP : P * P = P) :
    (luders P rho).trace = (rho * P).trace := by
  show (P * rho * P).trace = (rho * P).trace
  rw [Matrix.trace_mul_comm (P * rho) P, ← Matrix.mul_assoc, hP, Matrix.trace_mul_comm]

omit [DecidableEq ι] in
/-- Eq. (4a): repeating the same projective measurement leaves the post-measurement
state unchanged, `P (P ρ P) P = P ρ P`. -/
public theorem luders_idem (P rho : Matrix ι ι ℂ) (hP : P * P = P) :
    luders P (luders P rho) = luders P rho := by
  show P * (P * rho * P) * P = P * rho * P
  rw [show P * (P * rho * P) * P = (P * P) * rho * (P * P) by
        simp only [Matrix.mul_assoc]]
  simp only [hP]

/-! ## Joint quasi-probability and the inversion formula -/

/-- Eq. (13): `G_{k'k}(ε₁) = δ_{k'k} + λ(ε₁)(1 − δ_{k'k})`. -/
public def G (lam : ℂ) (k' k : ι) : ℂ :=
  if k' = k then 1 else lam

omit [Fintype ι] in
/-- Eq. (13): for `λ(ε₁) ≠ 0` the kernel `G` is invertible, with inverse
`δ_{k'k} + λ(ε₁)⁻¹(1 − δ_{k'k})`. -/
public theorem G_mul_inv (lam : ℂ) (hlam : lam ≠ 0) (k' k : ι) :
    G lam k' k * (if k' = k then 1 else lam⁻¹) = 1 := by
  by_cases h : k' = k
  · simp [G, h]
  · have h1 : G lam k' k = lam := by simp [G, h]
    have h2 : (if k' = k then (1 : ℂ) else lam⁻¹) = lam⁻¹ := by simp [h]
    rw [h1, h2, mul_inv_cancel₀ hlam]

/-- Eq. (12): the joint quasi-probability
`W₁₁^{(P_μ←P_k)}(ε₁) = ∑_{k'} G_{k'k}(ε₁) ⟨k|ρ|k'⟩ ⟨k'|μ⟩ ⟨μ|k⟩`,
written with `u μ k = ⟨μ|k⟩`. -/
public def quasiProb (lam : ℂ) (rho : Matrix ι ι ℂ) (u : ι → ι → ℂ) (k mu : ι) : ℂ :=
  ∑ k', G lam k' k * rho k k' * (star (u mu k') * u mu k)

/-- Eq. (11) in the infinitely strong coupling limit `λ(ε₁) → 0`: only the diagonal
matrix element `ρ_{kk}` survives, `W₁₁ → ρ_{kk} |⟨μ|k⟩|²`. -/
public theorem quasiProb_zero (rho : Matrix ι ι ℂ) (u : ι → ι → ℂ) (k mu : ι) :
    quasiProb 0 rho u k mu = rho k k * (star (u mu k) * u mu k) := by
  simp only [quasiProb]
  rw [Finset.sum_eq_single k]
  · simp [G]
  · intro b _ hb
    simp [G, hb]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Eq. (11) in the weak coupling limit `λ(ε₁) → 1`: the quasi-probability reduces to
the sequential amplitude `⟨k|ρ|μ⟩⟨μ|k⟩`. -/
public theorem quasiProb_one (rho : Matrix ι ι ℂ) (u : ι → ι → ℂ) (k mu : ι) :
    quasiProb 1 rho u k mu = (∑ k', rho k k' * star (u mu k')) * u mu k := by
  have hG1 : ∀ b : ι, G 1 b k = 1 := by
    intro b
    by_cases h : b = k <;> simp [G, h]
  simp only [quasiProb]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [hG1 b, one_mul]
  ring

/-- Eq. (15a): the inversion formula
`⟨k|ρ|k'⟩ = ∑_μ W₁₁(k,μ) G_{k'k}(ε₁)⁻¹ ⟨μ|k'⟩/⟨μ|k⟩`. -/
public def reconstruct (lam : ℂ) (W : ι → ι → ℂ) (u : ι → ι → ℂ) (k k' : ι) : ℂ :=
  ∑ mu, W k mu * u mu k' * (u mu k)⁻¹ * (G lam k' k)⁻¹

/-- Eqs. (14) and (15a): inverting Eq. (12) recovers every matrix element of the state,
`∑_μ W₁₁(k,μ) G_{k'k}(ε₁)⁻¹ ⟨μ|k'⟩/⟨μ|k⟩ = ⟨k|ρ|k'⟩`, provided `λ(ε₁) ≠ 0`
and the two bases have no mutually orthogonal vectors (`⟨μ|k⟩ ≠ 0`). -/
public theorem reconstruct_eq (lam : ℂ) (rho : Matrix ι ι ℂ) (u : ι → ι → ℂ)
    (hlam : lam ≠ 0) (hu0 : ∀ mu k, u mu k ≠ 0)
    (hu : ∀ a b : ι, ∑ mu, star (u mu a) * u mu b = if a = b then (1 : ℂ) else 0) :
    ∀ k k' : ι, reconstruct lam (quasiProb lam rho u) u k k' = rho k k' := by
  intro k k'
  have hG : G lam k' k ≠ 0 := by
    by_cases h : k' = k
    · simp [G, h]
    · have h1 : G lam k' k = lam := by simp [G, h]
      rw [h1]
      exact hlam
  show (∑ mu, quasiProb lam rho u k mu * u mu k' * (u mu k)⁻¹ * (G lam k' k)⁻¹) = rho k k'
  apply mul_right_cancel₀ hG
  rw [Finset.sum_mul]
  calc
    ∑ mu, quasiProb lam rho u k mu * u mu k' * (u mu k)⁻¹ * (G lam k' k)⁻¹ * G lam k' k
        = ∑ mu, quasiProb lam rho u k mu * u mu k' * (u mu k)⁻¹ := by
          apply Finset.sum_congr rfl
          intro mu _
          calc
            quasiProb lam rho u k mu * u mu k' * (u mu k)⁻¹ * (G lam k' k)⁻¹ * G lam k' k
                = (quasiProb lam rho u k mu * u mu k' * (u mu k)⁻¹) *
                    ((G lam k' k)⁻¹ * G lam k' k) := by ring
            _ = quasiProb lam rho u k mu * u mu k' * (u mu k)⁻¹ := by
                  rw [inv_mul_cancel₀ hG, mul_one]
    _ = ∑ mu, (∑ k'', G lam k'' k * rho k k'' * (star (u mu k'') * u mu k)) *
            u mu k' * (u mu k)⁻¹ := by
          apply Finset.sum_congr rfl
          intro mu _
          rfl
    _ = ∑ mu, ∑ k'', G lam k'' k * rho k k'' * (star (u mu k'') * u mu k) *
            u mu k' * (u mu k)⁻¹ := by
          apply Finset.sum_congr rfl
          intro mu _
          rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ k'', ∑ mu, G lam k'' k * rho k k'' * (star (u mu k'') * u mu k) *
            u mu k' * (u mu k)⁻¹ := by
          rw [Finset.sum_comm]
    _ = ∑ k'', ∑ mu, (G lam k'' k * rho k k'') * (star (u mu k'') * u mu k') := by
          apply Finset.sum_congr rfl
          intro k'' _
          apply Finset.sum_congr rfl
          intro mu _
          calc
            G lam k'' k * rho k k'' * (star (u mu k'') * u mu k) * u mu k' * (u mu k)⁻¹
                = (G lam k'' k * rho k k'') * (star (u mu k'') * u mu k') *
                    ((u mu k) * (u mu k)⁻¹) := by ring
            _ = (G lam k'' k * rho k k'') * (star (u mu k'') * u mu k') := by
                  rw [mul_inv_cancel₀ (hu0 mu k), mul_one]
    _ = ∑ k'', (G lam k'' k * rho k k'') * ∑ mu, star (u mu k'') * u mu k' := by
          apply Finset.sum_congr rfl
          intro k'' _
          rw [Finset.mul_sum]
    _ = ∑ k'', (G lam k'' k * rho k k'') * (if k'' = k' then (1 : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro k'' _
          rw [hu k'' k']
    _ = G lam k' k * rho k k' := by
          rw [Finset.sum_eq_single k']
          · simp
          · intro b _ hb
            simp [hb]
          · intro hk
            exact absurd (Finset.mem_univ k') hk
    _ = rho k k' * G lam k' k := by ring

/-- Eq. (19): the transform of the observable `O` in the two complementary bases,
`O(μ,k,ε₁) = (1 − λ(ε₁)⁻¹)⟨k|O|k⟩ + λ(ε₁)⁻¹ ⟨μ|O|k⟩/⟨μ|k⟩`. -/
public def transform (lam : ℂ) (O : Matrix ι ι ℂ) (u : ι → ι → ℂ) (k mu : ι) : ℂ :=
  (1 - lam⁻¹) * O k k + lam⁻¹ * (∑ i, u mu i * O i k) * (u mu k)⁻¹

omit [DecidableEq ι] in
/-- Eq. (19) at `λ(ε₁) = 1`: the transform reduces to `⟨μ|O|k⟩/⟨μ|k⟩`. -/
public theorem transform_one (O : Matrix ι ι ℂ) (u : ι → ι → ℂ) (k mu : ι) :
    transform 1 O u k mu = (∑ i, u mu i * O i k) * (u mu k)⁻¹ := by
  simp [transform]

end

end QatlibQuantumMeasurement.Papers.SuccessiveQST12
