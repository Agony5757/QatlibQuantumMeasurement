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
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped Matrix
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.CSBounds12

@[expose] public section

/-! ## Ambient space and norms (Section I B) -/

/-- The `d × d` complex matrices, the ambient space of density operators (`H_d`, Section I B). -/
public abbrev Mat (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℂ

/-- Squared Frobenius norm `‖X‖_F^2 = Tr(X†X) = ∑_{i,j} |X_{ij}|^2` (Section I B). -/
public noncomputable def frobSq {d : ℕ} (X : Mat d) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

/-- Frobenius norm `‖X‖_F = sqrt (Tr(X†X))` (Section I B). -/
public noncomputable def frobNorm {d : ℕ} (X : Mat d) : ℝ := Real.sqrt (frobSq X)

/-- Squared Euclidean norm `‖v‖_2^2 = ∑_i v_i^2` on measurement vectors (Eq. (1)). -/
public def l2Sq {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i, (v i) ^ 2

/-- Euclidean norm `‖v‖_2` on measurement vectors (Eq. (1)). -/
public noncomputable def l2Norm {m : ℕ} (v : Fin m → ℝ) : ℝ := Real.sqrt (l2Sq v)

/-- Section I B: the squared Frobenius norm is nonnegative. -/
public theorem frobSq_nonneg {d : ℕ} (X : Mat d) : 0 ≤ frobSq X := by
  unfold frobSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖X i j‖

/-- Section I B: the Frobenius norm is nonnegative. -/
public theorem frobNorm_nonneg {d : ℕ} (X : Mat d) : 0 ≤ frobNorm X := by
  unfold frobNorm
  exact Real.sqrt_nonneg _

/-- Section I B: the Frobenius norm squares to the squared Frobenius norm. -/
public theorem frobNorm_sq {d : ℕ} (X : Mat d) : frobNorm X ^ 2 = frobSq X := by
  unfold frobNorm
  exact Real.sq_sqrt (frobSq_nonneg X)

/-- Section I B: a matrix whose Frobenius norm vanishes is the zero matrix. -/
public theorem frobSq_eq_zero {d : ℕ} {X : Mat d} (h : frobSq X = 0) : X = 0 := by
  change ∑ i, ∑ j, ‖X i j‖ ^ 2 = 0 at h
  ext i j
  have hrow : ∑ j, ‖X i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖X i j‖)).mp h i (Finset.mem_univ i)
  have hterm : ‖X i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖X i j‖)).mp hrow j (Finset.mem_univ j)
  have hsq : ‖X i j‖ * ‖X i j‖ = 0 := by simpa [pow_two] using hterm
  have hnorm : ‖X i j‖ = 0 := by
    rcases mul_eq_zero.mp hsq with h' | h' <;> exact h'
  simpa using (norm_eq_zero.mp hnorm)

/-- Eq. (1): the squared measurement norm is nonnegative. -/
public theorem l2Sq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ l2Sq v := by
  unfold l2Sq
  exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

/-- Eq. (1): the measurement norm is nonnegative. -/
public theorem l2Norm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ l2Norm v := by
  unfold l2Norm
  exact Real.sqrt_nonneg _

/-- Eq. (1): the measurement norm squares to the squared measurement norm. -/
public theorem l2Norm_sq {m : ℕ} (v : Fin m → ℝ) : l2Norm v ^ 2 = l2Sq v := by
  unfold l2Norm
  exact Real.sq_sqrt (l2Sq_nonneg v)

/-- Eq. (1): a measurement vector with vanishing Euclidean norm is zero. -/
public theorem l2Sq_eq_zero {m : ℕ} {v : Fin m → ℝ} (h : l2Sq v = 0) : v = 0 := by
  change ∑ i, (v i) ^ 2 = 0 at h
  funext i
  have hterm : (v i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp h i (Finset.mem_univ i)
  have hsq : v i * v i = 0 := by simpa [pow_two] using hterm
  rcases mul_eq_zero.mp hsq with h' | h' <;> simpa using h'

/-- Eq. (2): negation preserves the squared measurement norm. -/
public theorem l2Sq_neg {m : ℕ} (v : Fin m → ℝ) : l2Sq (-v) = l2Sq v := by
  unfold l2Sq
  show ∑ i, (-(v i)) ^ 2 = ∑ i, (v i) ^ 2
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Eq. (2): `‖u + v‖_2^2 ≤ 2‖u‖_2^2 + 2‖v‖_2^2`, the elementary noise-propagation bound. -/
public theorem l2Sq_add_le {m : ℕ} (u v : Fin m → ℝ) :
    l2Sq (u + v) ≤ 2 * l2Sq u + 2 * l2Sq v := by
  unfold l2Sq
  show ∑ i, (u i + v i) ^ 2 ≤ 2 * (∑ i, (u i) ^ 2) + 2 * (∑ i, (v i) ^ 2)
  calc
    ∑ i, (u i + v i) ^ 2 ≤ ∑ i, (2 * (u i) ^ 2 + 2 * (v i) ^ 2) := by
      exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - v i)]
    _ = 2 * (∑ i, (u i) ^ 2) + 2 * (∑ i, (v i) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-! ## Pauli sampling operator and observables (Section II A) -/

/-- Eq. (1): the Pauli sampling operator `(A ρ)_i = sqrt(d/m) Tr(P_i ρ)`. -/
public noncomputable def pauliSampling {d m : ℕ} (P : Fin m → Mat d) (ρ : Mat d) : Fin m → ℝ :=
  fun i => Real.sqrt ((d : ℝ) / (m : ℝ)) * (Matrix.trace (P i * ρ)).re

/-- Eq. (1) and the normalization remark: the adjoint `A*(y) = (d/m) ∑_i y_i P_i`. -/
public noncomputable def pauliAdjoint {d m : ℕ} (P : Fin m → Mat d) (y : Fin m → ℝ) : Mat d :=
  ((d : ℝ) / (m : ℝ)) • ∑ i, (y i) • P i

/-- Section II A: a family of Pauli observables is a family of Hermitian unitaries. -/
public def IsPauliFamily {d m : ℕ} (P : Fin m → Mat d) : Prop :=
  ∀ i, (P i)ᴴ = P i ∧ (P i) * (P i) = 1

/-- Section II A: Pauli observables are Hermitian. -/
public theorem isPauliFamily_hermitian {d m : ℕ} {P : Fin m → Mat d} (h : IsPauliFamily P)
    (i : Fin m) : (P i)ᴴ = P i := by
  unfold IsPauliFamily at h
  exact (h i).1

/-- Eq. (1): evaluation formula for the Pauli sampling operator. -/
public theorem pauliSampling_apply {d m : ℕ} (P : Fin m → Mat d) (ρ : Mat d) (i : Fin m) :
    pauliSampling P ρ i = Real.sqrt ((d : ℝ) / (m : ℝ)) * (Matrix.trace (P i * ρ)).re := rfl

/-- Eq. (1): evaluation formula for the adjoint sampling operator. -/
public theorem pauliAdjoint_apply {d m : ℕ} (P : Fin m → Mat d) (y : Fin m → ℝ) :
    pauliAdjoint P y = ((d : ℝ) / (m : ℝ)) • ∑ i, (y i) • P i := rfl

/-! ## Density operators (Section I B) -/

/-- Section I B: Hermitian `d × d` matrices, the real space `H_d`. -/
public def IsHermitian {d : ℕ} (X : Mat d) : Prop := Xᴴ = X

/-- Section I B: a density operator is Hermitian, positive semidefinite and of unit trace. -/
public def IsDensityMatrix {d : ℕ} (ρ : Mat d) : Prop :=
  IsHermitian ρ ∧ Matrix.PosSemidef ρ ∧ Matrix.trace ρ = 1

/-- Section I B: density operators have unit trace. -/
public theorem isDensityMatrix_trace {d : ℕ} {ρ : Mat d} (h : IsDensityMatrix ρ) :
    Matrix.trace ρ = 1 := by
  unfold IsDensityMatrix at h
  exact h.2.2

/-! ## Restricted isometry property (Eq. (5)) -/

/-- Eq. (5): the rank-`r` restricted isometry property with constant `δ`; `rankLe X r` represents
`rank X ≤ r` and is kept as a parameter. -/
public def SatisfiesRIP {d m : ℕ} (A : Mat d → Fin m → ℝ) (rankLe : Mat d → ℕ → Prop)
    (r : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧
    ∀ X : Mat d, rankLe X r →
      (1 - δ) * frobSq X ≤ l2Sq (A X) ∧ l2Sq (A X) ≤ (1 + δ) * frobSq X

/-- Eq. (5): the RIP constant is nonnegative. -/
public theorem rip_delta_nonneg {d m : ℕ} {A : Mat d → Fin m → ℝ} {rankLe : Mat d → ℕ → Prop}
    {r : ℕ} {δ : ℝ} (h : SatisfiesRIP A rankLe r δ) : 0 ≤ δ := by
  unfold SatisfiesRIP at h
  exact h.1

/-- Eq. (5): the RIP constant is strictly smaller than one. -/
public theorem rip_delta_lt_one {d m : ℕ} {A : Mat d → Fin m → ℝ} {rankLe : Mat d → ℕ → Prop}
    {r : ℕ} {δ : ℝ} (h : SatisfiesRIP A rankLe r δ) : δ < 1 := by
  unfold SatisfiesRIP at h
  exact h.2.1

/-- Eq. (5), lower bound: `(1 - δ)‖X‖_F^2 ≤ ‖A(X)‖_2^2` on rank-`r` matrices. -/
public theorem rip_lower {d m : ℕ} {A : Mat d → Fin m → ℝ} {rankLe : Mat d → ℕ → Prop}
    {r : ℕ} {δ : ℝ} (h : SatisfiesRIP A rankLe r δ) {X : Mat d} (hX : rankLe X r) :
    (1 - δ) * frobSq X ≤ l2Sq (A X) := by
  unfold SatisfiesRIP at h
  exact (h.2.2 X hX).1

/-- Eq. (5), upper bound: `‖A(X)‖_2^2 ≤ (1 + δ)‖X‖_F^2` on rank-`r` matrices. -/
public theorem rip_upper {d m : ℕ} {A : Mat d → Fin m → ℝ} {rankLe : Mat d → ℕ → Prop}
    {r : ℕ} {δ : ℝ} (h : SatisfiesRIP A rankLe r δ) {X : Mat d} (hX : rankLe X r) :
    l2Sq (A X) ≤ (1 + δ) * frobSq X := by
  unfold SatisfiesRIP at h
  exact (h.2.2 X hX).2

/-! ## Deterministic exact recovery -/

/-- Eq. (5): `A` is injective on rank-`r` matrices, so noiseless data determine `X` exactly. -/
public theorem rip_injective_on_low_rank {d m : ℕ} {A : Mat d → Fin m → ℝ}
    {rankLe : Mat d → ℕ → Prop} {r : ℕ} {δ : ℝ} {X : Mat d}
    (hRIP : SatisfiesRIP A rankLe r δ) (hX : rankLe X r) (hzero : A X = 0) : X = 0 := by
  have hlen : l2Sq (A X) = 0 := by
    rw [hzero]
    simp [l2Sq]
  have hlow := rip_lower hRIP hX
  rw [hlen] at hlow
  have ha0 : 0 < 1 - δ := by linarith [rip_delta_lt_one hRIP]
  have hnonneg : 0 ≤ (1 - δ) * frobSq X := mul_nonneg (le_of_lt ha0) (frobSq_nonneg X)
  have heq : (1 - δ) * frobSq X = 0 := le_antisymm hlow hnonneg
  have hF : frobSq X = 0 := by
    rcases mul_eq_zero.mp heq with h' | h'
    · linarith
    · exact h'
  exact frobSq_eq_zero hF

/-- Eq. (5) with the `λ = 0` case of Eq. (3): every feasible rank-`r` estimate equals `ρ`. -/
public theorem exact_recovery {d m : ℕ} {A : Mat d → Fin m → ℝ}
    {rankLe : Mat d → ℕ → Prop} {r : ℕ} {δ : ℝ} {ρ ρhat : Mat d}
    (hRIP : SatisfiesRIP A rankLe r δ) (hrank : rankLe (ρhat - ρ) r)
    (hfit : l2Sq (A (ρhat - ρ)) ≤ 0) : ρhat = ρ := by
  have h0 : l2Sq (A (ρhat - ρ)) = 0 := le_antisymm hfit (l2Sq_nonneg _)
  have hzero : A (ρhat - ρ) = 0 := l2Sq_eq_zero h0
  have hsub : ρhat - ρ = 0 := rip_injective_on_low_rank hRIP hrank hzero
  exact sub_eq_zero.mp hsub

/-! ## Noise model and the matrix Dantzig selector (Eqs. (2)-(3)) -/

/-- Eq. (2): `y = A(ρ) + z`, with `z` the statistical noise. -/
public def NoiseModel {d m : ℕ} (A : Mat d → Fin m → ℝ) (ρ : Mat d) (y z : Fin m → ℝ) : Prop :=
  y = A ρ + z

/-- Eq. (2): the noise level `λ` bounds the noise, `‖z‖_2^2 ≤ λ^2`. -/
public def NoiseLevel {m : ℕ} (z : Fin m → ℝ) (lam : ℝ) : Prop :=
  l2Sq z ≤ lam ^ 2

/-- Eq. (3), data-fidelity form of the feasible set: `‖A(X) - y‖_2^2 ≤ λ^2`. -/
public def DantzigFeasible {d m : ℕ} (A : Mat d → Fin m → ℝ) (y : Fin m → ℝ) (lam : ℝ)
    (X : Mat d) : Prop :=
  l2Sq (A X - y) ≤ lam ^ 2

/-- Eq. (3), dual-residual form of the feasible set: `‖A*(A(X) - y)‖_F ≤ λ`. -/
public noncomputable def DantzigFeasibleDual {d m : ℕ} (A : Mat d → Fin m → ℝ)
    (Astar : (Fin m → ℝ) → Mat d) (y : Fin m → ℝ) (lam : ℝ) (X : Mat d) : Prop :=
  frobNorm (Astar (A X - y)) ≤ lam

/-- Eqs. (2)-(3): noise within level `λ` makes the true state feasible. -/
public theorem data_fidelity_of_noise {d m : ℕ} {A : Mat d → Fin m → ℝ} {ρ : Mat d}
    {y z : Fin m → ℝ} {lam : ℝ} (hy : NoiseModel A ρ y z) (hz : NoiseLevel z lam) :
    DantzigFeasible A y lam ρ := by
  unfold NoiseModel at hy
  unfold NoiseLevel at hz
  unfold DantzigFeasible
  have hsub : A ρ - y = -z := by
    rw [hy]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [hsub, l2Sq_neg]
  exact hz

/-- Eq. (3): the matrix Dantzig selector minimizes the nuclear norm over the feasible set. -/
public def IsDantzigSelector {d m : ℕ} (A : Mat d → Fin m → ℝ) (y : Fin m → ℝ) (lam : ℝ)
    (τ : Mat d → ℝ) (X : Mat d) : Prop :=
  DantzigFeasible A y lam X ∧ ∀ Y : Mat d, DantzigFeasible A y lam Y → τ X ≤ τ Y

/-- Eq. (3): a Dantzig selector is feasible. -/
public theorem dantzig_selector_feasible {d m : ℕ} {A : Mat d → Fin m → ℝ} {y : Fin m → ℝ}
    {lam : ℝ} {τ : Mat d → ℝ} {X : Mat d} (h : IsDantzigSelector A y lam τ X) :
    DantzigFeasible A y lam X := by
  unfold IsDantzigSelector at h
  exact h.1

/-- Eq. (3): trace-norm minimality of the matrix Dantzig selector over the feasible set. -/
public theorem dantzig_selector_minimal {d m : ℕ} {A : Mat d → Fin m → ℝ} {y : Fin m → ℝ}
    {lam : ℝ} {τ : Mat d → ℝ} {X Y : Mat d}
    (hX : IsDantzigSelector A y lam τ X) (hY : DantzigFeasible A y lam Y) : τ X ≤ τ Y := by
  unfold IsDantzigSelector at hX
  exact hX.2 Y hY

/-! ## Deterministic error bounds (Theorem 1) -/

/-- Eqs. (2)-(3): if `ρ` and `ρ̂` are both `λ`-faithful to the data, then
`‖A(ρ̂ - ρ)‖_2^2 ≤ 4 λ^2`. -/
public theorem l2Sq_residual_le {d m : ℕ} {A : Mat d → Fin m → ℝ}
    (hA : ∀ X Y : Mat d, A (X - Y) = A X - A Y)
    {ρ ρhat : Mat d} {y : Fin m → ℝ} {lam : ℝ}
    (h1 : l2Sq (A ρhat - y) ≤ lam ^ 2) (h2 : l2Sq (A ρ - y) ≤ lam ^ 2) :
    l2Sq (A (ρhat - ρ)) ≤ 4 * lam ^ 2 := by
  have hsub : A (ρhat - ρ) = (A ρhat - y) - (A ρ - y) := by
    rw [hA]
    funext i
    simp only [Pi.sub_apply]
    ring
  rw [hsub]
  have hsplit : (A ρhat - y) - (A ρ - y) = (A ρhat - y) + (-(A ρ - y)) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [hsplit]
  have h := l2Sq_add_le (A ρhat - y) (-(A ρ - y))
  rw [l2Sq_neg] at h
  linarith

/-- Theorem 1 (Section II C), Frobenius core: Eq. (5) at rank `r`, a rank-`r` residual and
noise level `λ` give `(1 - δ)‖ρ̂ - ρ‖_F ≤ 2 λ`, i.e. `‖ρ̂ - ρ‖_F ≤ 2 λ / (1 - δ)`. -/
public theorem frobenius_error_bound {d m : ℕ} {A : Mat d → Fin m → ℝ}
    {rankLe : Mat d → ℕ → Prop} {r : ℕ} {δ lam : ℝ} {ρ ρhat : Mat d}
    (hRIP : SatisfiesRIP A rankLe r δ) (hrank : rankLe (ρhat - ρ) r)
    (hfit : l2Sq (A (ρhat - ρ)) ≤ 4 * lam ^ 2) (hlam : 0 ≤ lam) :
    (1 - δ) * frobNorm (ρhat - ρ) ≤ 2 * lam := by
  have h1 : (1 - δ) * frobSq (ρhat - ρ) ≤ 4 * lam ^ 2 :=
    le_trans (rip_lower hRIP hrank) hfit
  have ha0 : 0 ≤ 1 - δ := by linarith [rip_delta_lt_one hRIP]
  have ha1 : 1 - δ ≤ 1 := by linarith [rip_delta_nonneg hRIP]
  have hsqeq : ((1 - δ) * frobNorm (ρhat - ρ)) ^ 2 = (1 - δ) ^ 2 * frobSq (ρhat - ρ) := by
    rw [mul_pow, frobNorm_sq]
  have hbound : (1 - δ) ^ 2 * frobSq (ρhat - ρ) ≤ (2 * lam) ^ 2 := by
    have hstep : (1 - δ) ^ 2 * frobSq (ρhat - ρ)
        = (1 - δ) * ((1 - δ) * frobSq (ρhat - ρ)) := by ring
    rw [hstep]
    calc
      (1 - δ) * ((1 - δ) * frobSq (ρhat - ρ)) ≤ (1 - δ) * (4 * lam ^ 2) :=
        mul_le_mul_of_nonneg_left h1 ha0
      _ ≤ 1 * (4 * lam ^ 2) := mul_le_mul_of_nonneg_right ha1 (by nlinarith [sq_nonneg lam])
      _ = (2 * lam) ^ 2 := by ring
  have hsq : ((1 - δ) * frobNorm (ρhat - ρ)) ^ 2 ≤ (2 * lam) ^ 2 := by
    rw [hsqeq]
    exact hbound
  have habs : |(1 - δ) * frobNorm (ρhat - ρ)| ≤ |2 * lam| := sq_le_sq.mp hsq
  rw [abs_of_nonneg (mul_nonneg ha0 (frobNorm_nonneg (ρhat - ρ))),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam)] at habs
  exact habs

/-- Theorem 1 (Section II C), Dantzig form: Eqs. (2)-(5) with Eq. (5) at rank `2r` give
`(1 - δ)‖ρ̂_DS - ρ‖_F ≤ 2 λ`. -/
public theorem dantzig_error_bound {d m : ℕ} {A : Mat d → Fin m → ℝ}
    {rankLe : Mat d → ℕ → Prop} {r : ℕ} {δ lam : ℝ} {ρ ρhat : Mat d} {y : Fin m → ℝ}
    {τ : Mat d → ℝ}
    (hRIP : SatisfiesRIP A rankLe (2 * r) δ) (hrank : rankLe (ρhat - ρ) (2 * r))
    (hA : ∀ X Y : Mat d, A (X - Y) = A X - A Y)
    (hSel : IsDantzigSelector A y lam τ ρhat) (hfitρ : DantzigFeasible A y lam ρ)
    (hlam : 0 ≤ lam) :
    (1 - δ) * frobNorm (ρhat - ρ) ≤ 2 * lam := by
  have hfitρhat : DantzigFeasible A y lam ρhat := dantzig_selector_feasible hSel
  unfold DantzigFeasible at hfitρhat hfitρ
  exact frobenius_error_bound hRIP hrank (l2Sq_residual_le hA hfitρhat hfitρ) hlam

/-! ## Matrix Lasso (Eq. (4)) -/

/-- Eq. (4): the matrix Lasso objective `½‖A(X) - y‖_2^2 + µ‖X‖_tr`. -/
public noncomputable def lassoObjective {d m : ℕ} (A : Mat d → Fin m → ℝ) (y : Fin m → ℝ)
    (mu : ℝ) (τ : Mat d → ℝ) (X : Mat d) : ℝ :=
  (1 / 2) * l2Sq (A X - y) + mu * τ X

/-- Eq. (4): the matrix Lasso estimator is a minimizer of the regularized objective. -/
public def IsLassoEstimator {d m : ℕ} (A : Mat d → Fin m → ℝ) (y : Fin m → ℝ) (mu : ℝ)
    (τ : Mat d → ℝ) (X : Mat d) : Prop :=
  ∀ Y : Mat d, lassoObjective A y mu τ X ≤ lassoObjective A y mu τ Y

/-- Eq. (4): if `0 ≤ mu` and `τ Y ≤ τ X`, a Lasso minimizer `X` fits the data at least as well
as `Y`. -/
public theorem lasso_fit_le {d m : ℕ} {A : Mat d → Fin m → ℝ} {y : Fin m → ℝ} {mu : ℝ}
    {τ : Mat d → ℝ} {X Y : Mat d}
    (hmu : 0 ≤ mu) (hX : IsLassoEstimator A y mu τ X) (hτ : τ Y ≤ τ X) :
    l2Sq (A X - y) ≤ l2Sq (A Y - y) := by
  unfold IsLassoEstimator at hX
  have hobj : lassoObjective A y mu τ X ≤ lassoObjective A y mu τ Y := hX Y
  unfold lassoObjective at hobj
  have hτ' : mu * τ Y ≤ mu * τ X := mul_le_mul_of_nonneg_left hτ hmu
  linarith

/-- Eq. (4) with Theorem 1: a Lasso estimator with `τ ρ ≤ τ ρ̂` satisfies
`(1 - δ)‖ρ̂_Lasso - ρ‖_F ≤ 2 λ`. -/
public theorem lasso_error_bound {d m : ℕ} {A : Mat d → Fin m → ℝ}
    {rankLe : Mat d → ℕ → Prop} {r : ℕ} {δ lam mu : ℝ} {ρ ρhat : Mat d} {y : Fin m → ℝ}
    {τ : Mat d → ℝ}
    (hRIP : SatisfiesRIP A rankLe (2 * r) δ) (hrank : rankLe (ρhat - ρ) (2 * r))
    (hA : ∀ X Y : Mat d, A (X - Y) = A X - A Y)
    (hLasso : IsLassoEstimator A y mu τ ρhat) (hmu : 0 ≤ mu) (hτ : τ ρ ≤ τ ρhat)
    (hfitρ : DantzigFeasible A y lam ρ) (hlam : 0 ≤ lam) :
    (1 - δ) * frobNorm (ρhat - ρ) ≤ 2 * lam := by
  have hfitρhat : l2Sq (A ρhat - y) ≤ l2Sq (A ρ - y) := lasso_fit_le hmu hLasso hτ
  unfold DantzigFeasible at hfitρ
  have h1 : l2Sq (A ρhat - y) ≤ lam ^ 2 := le_trans hfitρhat hfitρ
  exact frobenius_error_bound hRIP hrank (l2Sq_residual_le hA h1 hfitρ) hlam

/-! ## Trace-norm (`‖·‖_1`) error bounds -/

/-- Theorem 1 (Section II C), trace-norm form: the rank-`r` Schatten inequality
`‖X‖_1 ≤ √r ‖X‖_F` and the Frobenius bound give `(1 - δ)‖X‖_1 ≤ 2 √r λ`. -/
public theorem trace_norm_from_frobenius {d : ℕ} {r : ℕ} {δ lam : ℝ} {X : Mat d}
    {τ : Mat d → ℝ}
    (hSchatten : τ X ≤ Real.sqrt r * frobNorm X)
    (hFrob : (1 - δ) * frobNorm X ≤ 2 * lam)
    (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (1 - δ) * τ X ≤ Real.sqrt r * (2 * lam) := by
  have ha0 : 0 ≤ 1 - δ := by linarith
  have h1 : (1 - δ) * τ X ≤ (1 - δ) * (Real.sqrt r * frobNorm X) :=
    mul_le_mul_of_nonneg_left hSchatten ha0
  have h2 : (1 - δ) * (Real.sqrt r * frobNorm X) = Real.sqrt r * ((1 - δ) * frobNorm X) := by
    ring
  have h3 : Real.sqrt r * ((1 - δ) * frobNorm X) ≤ Real.sqrt r * (2 * lam) :=
    mul_le_mul_of_nonneg_left hFrob (Real.sqrt_nonneg r)
  linarith

/-- Theorem 1 (Section II C) with Eq. (3): `(1 - δ)‖ρ̂_DS - ρ‖_1 ≤ 2 √r λ`. -/
public theorem dantzig_trace_norm_bound {d m : ℕ} {A : Mat d → Fin m → ℝ}
    {rankLe : Mat d → ℕ → Prop} {r : ℕ} {δ lam : ℝ} {ρ ρhat : Mat d} {y : Fin m → ℝ}
    {τ : Mat d → ℝ}
    (hSchatten : τ (ρhat - ρ) ≤ Real.sqrt r * frobNorm (ρhat - ρ))
    (hRIP : SatisfiesRIP A rankLe (2 * r) δ) (hrank : rankLe (ρhat - ρ) (2 * r))
    (hA : ∀ X Y : Mat d, A (X - Y) = A X - A Y)
    (hSel : IsDantzigSelector A y lam τ ρhat) (hfitρ : DantzigFeasible A y lam ρ)
    (hlam : 0 ≤ lam) :
    (1 - δ) * τ (ρhat - ρ) ≤ Real.sqrt r * (2 * lam) :=
  trace_norm_from_frobenius hSchatten
    (dantzig_error_bound hRIP hrank hA hSel hfitρ hlam)
    (rip_delta_nonneg hRIP) (rip_delta_lt_one hRIP)

/-- Theorem 2 (Section II C) with Eq. (4): `(1 - δ)‖ρ̂_Lasso - ρ‖_1 ≤ 2 √r λ`. -/
public theorem lasso_trace_norm_bound {d m : ℕ} {A : Mat d → Fin m → ℝ}
    {rankLe : Mat d → ℕ → Prop} {r : ℕ} {δ lam mu : ℝ} {ρ ρhat : Mat d} {y : Fin m → ℝ}
    {τ : Mat d → ℝ}
    (hSchatten : τ (ρhat - ρ) ≤ Real.sqrt r * frobNorm (ρhat - ρ))
    (hRIP : SatisfiesRIP A rankLe (2 * r) δ) (hrank : rankLe (ρhat - ρ) (2 * r))
    (hA : ∀ X Y : Mat d, A (X - Y) = A X - A Y)
    (hLasso : IsLassoEstimator A y mu τ ρhat) (hmu : 0 ≤ mu) (hτ : τ ρ ≤ τ ρhat)
    (hfitρ : DantzigFeasible A y lam ρ) (hlam : 0 ≤ lam) :
    (1 - δ) * τ (ρhat - ρ) ≤ Real.sqrt r * (2 * lam) :=
  trace_norm_from_frobenius hSchatten
    (lasso_error_bound hRIP hrank hA hLasso hmu hτ hfitρ hlam)
    (rip_delta_nonneg hRIP) (rip_delta_lt_one hRIP)

end

end QatlibQuantumMeasurement.Papers.CSBounds12
