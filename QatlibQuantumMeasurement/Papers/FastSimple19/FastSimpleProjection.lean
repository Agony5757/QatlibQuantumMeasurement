module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped ComplexOrder Matrix
open Matrix

namespace QatlibQuantumMeasurement.Papers.FastSimple19

@[expose] public section

variable {d : ℕ}

/-- Definition II.1, Eq. (1): the physical imposition operator associated with a
POVM element `E` and a probability `p`, acting on a matrix `ρ` by replacing its
Born prediction `Tr(ρ E)` with `p`. -/
public noncomputable def pio (E : Matrix (Fin d) (Fin d) ℂ) (p : ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ρ + ((p - Matrix.trace (ρ * E)) / Matrix.trace (E * E)) • E

/-- The linear part of the physical imposition operator, i.e. Eq. (1) with
`p = 0`: the orthogonal projection onto the hyperplane `Tr(ρ E) = 0`. -/
public noncomputable def pioLin (E : Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ρ - (Matrix.trace (ρ * E) / Matrix.trace (E * E)) • E

/-- Definition II.2: a generator state for the probability vector `p` is a state
whose Born probabilities equal `p` for every POVM element `E i`. -/
public def IsGeneratorState {ι : Type*} (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (p : ι → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i, Matrix.trace (ρ * E i) = p i

/-- The physical state space `D(H_d)` of Algorithm 1: Hermitian, positive
semidefinite matrices of unit trace. -/
public def IsPhysical (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Matrix.IsHermitian ρ ∧ Matrix.PosSemidef ρ ∧ Matrix.trace ρ = 1

/-- The composite map `T_{A_ℓ} ∘ ⋯ ∘ T_{A_1}` of Eq. (3), represented as a
right fold over the list of POVM elements. -/
public noncomputable def pioSeq {ι : Type*} (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (p : ι → ℂ) (l : List ι) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  l.foldr (fun i ρ => pio (E i) (p i) ρ) ρ

/-- The linear-inversion estimator `∑ i, p i • E i` built from measured
probabilities `p` and Hilbert–Schmidt dual elements `E`. -/
public noncomputable def linearInversionEstimator {ι : Type*} [Fintype ι]
    (E : ι → Matrix (Fin d) (Fin d) ℂ) (p : ι → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, p i • E i

/-- The empirical mean of `N` real samples, i.e. the empirical Pauli estimator
used in the statistical error analysis. -/
public noncomputable def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ k, x k) / (N : ℝ)

/-- Proposition II.1(1) (imposition of physical information): the operator of
Eq. (1) imposes the Born probability `p` on the outcome `E`,
`Tr[T_E^p(ρ) E] = p`. -/
public theorem pio_imposes (E : Matrix (Fin d) (Fin d) ℂ) (p : ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hE : Matrix.trace (E * E) ≠ 0) :
    Matrix.trace (pio E p ρ * E) = p := by
  unfold pio
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  field_simp [hE]
  ring

/-- Linear-inversion unbiasedness of the PIO update: if the target probability
is the Born probability of a state `ρ`, then the updated operator reproduces it,
whatever the input `ρ'` is. -/
public theorem pio_unbiased (E : Matrix (Fin d) (Fin d) ℂ)
    (ρ ρ' : Matrix (Fin d) (Fin d) ℂ) (hE : Matrix.trace (E * E) ≠ 0) :
    Matrix.trace (pio E (Matrix.trace (ρ * E)) ρ' * E) = Matrix.trace (ρ * E) :=
  pio_imposes E (Matrix.trace (ρ * E)) ρ' hE

/-- Fixed-point property following Eq. (2): an operator that already carries the
Born probability `p` for `E` is left unchanged by `T_E^p`. -/
public theorem pio_eq_self (E : Matrix (Fin d) (Fin d) ℂ) (p : ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (h : Matrix.trace (ρ * E) = p) :
    pio E p ρ = ρ := by
  unfold pio
  simp [h]

/-- Eq. (2): the physical imposition operator is an orthogonal projection,
`T_E^2 = T_E`. -/
public theorem pio_idem (E : Matrix (Fin d) (Fin d) ℂ) (p : ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hE : Matrix.trace (E * E) ≠ 0) :
    pio E p (pio E p ρ) = pio E p ρ :=
  pio_eq_self E p (pio E p ρ) (pio_imposes E p ρ hE)

/-- Proposition II.1(2) (composition of two physical imposition operators), in
the general POVM form with denominators `Tr(E_i^2)` and `Tr(E_j^2)`. -/
public theorem pio_comp (Ei Ej : Matrix (Fin d) (Fin d) ℂ) (pi pj : ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hi : Matrix.trace (Ei * Ei) ≠ 0) (hj : Matrix.trace (Ej * Ej) ≠ 0) :
    pio Ej pj (pio Ei pi ρ)
      = pio Ei pi ρ + pio Ej pj ρ - ρ
        - (((pi - Matrix.trace (ρ * Ei)) * Matrix.trace (Ei * Ej))
            / (Matrix.trace (Ei * Ei) * Matrix.trace (Ej * Ej))) • Ej := by
  have hprod : Matrix.trace (Ei * Ei) * Matrix.trace (Ej * Ej) ≠ 0 :=
    mul_ne_zero hi hj
  unfold pio
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul]
  field_simp [hi, hj, hprod]
  ring

/-- Eq. (3)–(4), orthogonal case: when the two POVM elements have vanishing
cross trace, the composition of their imposition operators is additive up to the
identity, `T_j ∘ T_i = T_i + T_j − id`. -/
public theorem pio_comp_of_trace_mul_eq_zero (Ei Ej : Matrix (Fin d) (Fin d) ℂ)
    (pi pj : ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hi : Matrix.trace (Ei * Ei) ≠ 0) (hj : Matrix.trace (Ej * Ej) ≠ 0)
    (hij : Matrix.trace (Ei * Ej) = 0) :
    pio Ej pj (pio Ei pi ρ) = pio Ei pi ρ + pio Ej pj ρ - ρ := by
  rw [pio_comp Ei Ej pi pj ρ hi hj, hij]
  simp

/-- Proposition III.1 / Eq. (6), pairwise core: physical imposition operators
with mutually orthogonal directions commute. -/
public theorem pio_commute_of_trace_mul_eq_zero (Ei Ej : Matrix (Fin d) (Fin d) ℂ)
    (pi pj : ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hi : Matrix.trace (Ei * Ei) ≠ 0) (hj : Matrix.trace (Ej * Ej) ≠ 0)
    (hij : Matrix.trace (Ei * Ej) = 0) :
    pio Ei pi (pio Ej pj ρ) = pio Ej pj (pio Ei pi ρ) := by
  rw [pio_comp_of_trace_mul_eq_zero Ej Ei pj pi ρ hj hi
        (by rwa [Matrix.trace_mul_comm]),
      pio_comp_of_trace_mul_eq_zero Ei Ej pi pj ρ hi hj hij]
  rw [add_comm (pio Ej pj ρ) (pio Ei pi ρ)]

/-- Definition II.2 and Eq. (2): every generator state is a fixed point of each
individual physical imposition operator. -/
public theorem generatorState_fixed {ι : Type*}
    (E : ι → Matrix (Fin d) (Fin d) ℂ) (p : ι → ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (h : IsGeneratorState E p ρ) (i : ι) :
    pio (E i) (p i) ρ = ρ :=
  pio_eq_self (E i) (p i) ρ (h i)

/-- Eq. (3) and Definition II.2: the composite map `T_{A_ℓ} ∘ ⋯ ∘ T_{A_1}` fixes
every generator state, so the Picard iteration of Algorithm 1 returns `ρ_gen`. -/
public theorem pioSeq_fixed {ι : Type*}
    (E : ι → Matrix (Fin d) (Fin d) ℂ) (p : ι → ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (h : IsGeneratorState E p ρ) (l : List ι) :
    pioSeq E p l ρ = ρ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      change pio (E i) (p i) (pioSeq E p l ρ) = ρ
      rw [ih, generatorState_fixed E p ρ h i]

/-- Linear-inversion unbiasedness for Pauli/MUB data: for a family of orthogonal
rank-one projectors, the estimator `∑ i, p i • E i` reproduces every measured
Born probability exactly, `Tr[ρ̂ E_j] = p_j`. -/
public theorem linearInversionEstimator_unbiased {ι : Type*} [Fintype ι]
    [DecidableEq ι] (E : ι → Matrix (Fin d) (Fin d) ℂ) (p : ι → ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ)
    (horth : ∀ i j, i ≠ j → E i * E j = 0)
    (hidem : ∀ i, E i * E i = E i) (htr : ∀ i, Matrix.trace (E i) = 1)
    (_hp : ∀ i, p i = Matrix.trace (ρ * E i)) (j : ι) :
    Matrix.trace (linearInversionEstimator E p * E j) = p j := by
  unfold linearInversionEstimator
  rw [Finset.sum_mul]
  simp only [Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have hsingle :
      ∑ i, p i * Matrix.trace (E i * E j) = p j * Matrix.trace (E j * E j) := by
    refine Finset.sum_eq_single j ?_ ?_
    · intro i _ hij
      rw [horth i j hij, Matrix.trace_zero, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsingle, hidem j, htr j, mul_one]

/-- Expansion of the sum of squared deviations about an arbitrary center `m`,
the algebraic form of the exact variance identity. -/
public theorem sum_sq_sub {N : ℕ} (x : Fin N → ℝ) (m : ℝ) :
    ∑ k, (x k - m) ^ 2
      = (∑ k, (x k) ^ 2) - 2 * m * (∑ k, x k) + (N : ℝ) * m ^ 2 := by
  have hpoint : ∀ k : Fin N, (x k - m) ^ 2 = (x k) ^ 2 - 2 * x k * m + m ^ 2 := by
    intro k
    ring
  have h1 : ∑ k, 2 * x k * m = 2 * m * (∑ k, x k) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h2 : ∑ _k : Fin N, m ^ 2 = (N : ℝ) * m ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]

/-- Exact variance identity for the empirical Pauli estimator: at the empirical
mean, the sum of squared deviations equals the mean of squares minus `N` times
the squared mean. -/
public theorem sampleVariance_identity {N : ℕ} (hN : (N : ℝ) ≠ 0)
    (x : Fin N → ℝ) :
    ∑ k, (x k - sampleMean x) ^ 2
      = (∑ k, (x k) ^ 2) - (N : ℝ) * (sampleMean x) ^ 2 := by
  rw [sum_sq_sub]
  unfold sampleMean
  field_simp [hN]
  ring

/-- Rank-`r` Frobenius-to-trace-norm conversion in squared form: for singular
values `σ`, `(∑ σ)^2 ≤ r ∑ σ^2`, the algebraic core of
`‖A‖_tr ≤ √rank(A) ‖A‖_F`. -/
public theorem traceNorm_sq_le_rank_mul_frobenius_sq {r : ℕ} (σ : Fin r → ℝ) :
    (∑ i, σ i) ^ 2 ≤ (r : ℝ) * ∑ i, (σ i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (Finset.univ : Finset (Fin r))) (f := σ) (g := fun _ => (1 : ℝ))
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm, mul_left_comm, mul_assoc] using h

/-- Rank-`r` Frobenius-to-trace-norm conversion: for nonnegative singular values
`σ`, `∑ σ ≤ √r √(∑ σ^2)`, i.e. `‖A‖_tr ≤ √rank(A) ‖A‖_F`. -/
public theorem traceNorm_le_sqrt_rank_mul_frobenius {r : ℕ} (σ : Fin r → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) :
    ∑ i, σ i ≤ Real.sqrt (r : ℝ) * Real.sqrt (∑ i, (σ i) ^ 2) := by
  have hsq := traceNorm_sq_le_rank_mul_frobenius_sq σ
  have hleft : 0 ≤ ∑ i, σ i := Finset.sum_nonneg fun i _ => hσ i
  calc
    ∑ i, σ i = Real.sqrt ((∑ i, σ i) ^ 2) := (Real.sqrt_sq hleft).symm
    _ ≤ Real.sqrt ((r : ℝ) * ∑ i, (σ i) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (r : ℝ) * Real.sqrt (∑ i, (σ i) ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r)]

/-- The linear part of the PIO annihilates the constraint direction:
`Tr[pioLin_E(ρ) E] = 0`. -/
public theorem pioLin_trace_mul (E : Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hE : Matrix.trace (E * E) ≠ 0) :
    Matrix.trace (pioLin E ρ * E) = 0 := by
  unfold pioLin
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  field_simp [hE]
  ring

/-- `pioLin_E` fixes exactly the hyperplane of operators already satisfying the
Born constraint `Tr(ρ E) = 0`. -/
public theorem pioLin_eq_self_iff (E : Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hE : Matrix.trace (E * E) ≠ 0) :
    pioLin E ρ = ρ ↔ Matrix.trace (ρ * E) = 0 := by
  constructor
  · intro h
    have h0 : Matrix.trace (pioLin E ρ * E) = Matrix.trace (ρ * E) := by rw [h]
    rw [pioLin_trace_mul E ρ hE] at h0
    exact h0.symm
  · intro h
    unfold pioLin
    rw [h]
    simp

/-- The linear part of the PIO is idempotent, the projection identity of Eq. (2)
for `p = 0`. -/
public theorem pioLin_idem (E : Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hE : Matrix.trace (E * E) ≠ 0) :
    pioLin E (pioLin E ρ) = pioLin E ρ :=
  (pioLin_eq_self_iff E (pioLin E ρ) hE).mpr (pioLin_trace_mul E ρ hE)

/-- The linear part of the PIO is self-adjoint with respect to the
Hilbert–Schmidt inner product `(ρ, σ) ↦ Tr(ρ σ)`. -/
public theorem pioLin_hsInner_self (E : Matrix (Fin d) (Fin d) ℂ)
    (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hE : Matrix.trace (E * E) ≠ 0) :
    Matrix.trace (pioLin E ρ * σ) = Matrix.trace (ρ * pioLin E σ) := by
  unfold pioLin
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm E σ]
  field_simp [hE]

/-- Proposition II.1(3), projection form: the linear part of the physical
imposition operator is the orthogonal projection onto the physical-information
hyperplane `{ρ | Tr(ρ E) = 0}`. The conjunction records idempotence,
self-adjointness for the Hilbert–Schmidt inner product, and vanishing on the
constraint direction. -/
public theorem pioLin_isOrthogonalProjection (E : Matrix (Fin d) (Fin d) ℂ)
    (hE : Matrix.trace (E * E) ≠ 0) :
    (∀ ρ, pioLin E (pioLin E ρ) = pioLin E ρ) ∧
      (∀ ρ σ, Matrix.trace (pioLin E ρ * σ) = Matrix.trace (ρ * pioLin E σ)) ∧
      (∀ ρ, Matrix.trace (pioLin E ρ * E) = 0) := by
  exact ⟨fun ρ => pioLin_idem E ρ hE,
    fun ρ σ => pioLin_hsInner_self E ρ σ hE,
    fun ρ => pioLin_trace_mul E ρ hE⟩

/-- The physical imposition operator fixes every physical state that already
reproduces the measured Born probability, i.e. the projection onto the
physical state space `D(H_d)` of Algorithm 1. -/
public theorem physicalState_pio_fixed (E : Matrix (Fin d) (Fin d) ℂ) (p : ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (_hρ : IsPhysical ρ)
    (h : Matrix.trace (ρ * E) = p) : pio E p ρ = ρ :=
  pio_eq_self E p ρ h

end

end QatlibQuantumMeasurement.Papers.FastSimple19
