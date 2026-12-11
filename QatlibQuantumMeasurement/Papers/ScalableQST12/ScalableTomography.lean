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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

open scoped Matrix
open scoped ComplexOrder

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ScalableQST12

/-!
# Scalable reconstruction of density matrices (arXiv:1207.0358v2)

Algebraic skeleton of the tomography scheme of Baumgratz, Gross, Cramer and Plenio.
The development formalizes:

* the size of the local data of Eq. (8) — all products of basis operators on `R`
  contiguous sites — which is `(N - R + 1) * (d^2)^R`, hence linear in `N`;
* the fact that, in an orthonormal operator basis, the coefficients of a reduction
  are recovered from local expectation values, Eq. (1);
* the locality of the maps `E_{IJ}`, which depend on the operator only through its
  reduction to `I ∪ J`, Eq. (3)–(4);
* the Moore–Penrose recursion of Eq. (7)/(A2) and the rank condition of Definition 1,
  which makes the comparison map of Eq. (A4) injective and propagates the identity of
  Theorem 1 along the chain, Eq. (6)/(A1)/(A8);
* the linear parameter count of matrix product operators, Eq. (B1);
* the error-propagation bounds of Eq. (9) and Fig. 2: amplification by small singular
  values and linear accumulation of the local errors in the system size.
-/

/-! ### States and geometry of the chain -/

/-- The to-be-reconstructed state `ρ̂` of Sec. I: a Hermitian, positive semidefinite
operator of unit trace on the `N`-site Hilbert space. -/
public def IsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Prop :=
  A.IsHermitian ∧ Matrix.PosSemidef A ∧ A.trace = 1

/-- A density matrix has unit trace by definition. -/
public theorem densityMatrix_trace_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h : IsDensityMatrix A) : A.trace = 1 :=
  h.2.2

/-- Geometry of the chain of Sec. I: `N` sites of local dimension `d`, with local
information on reductions to `R` contiguous sites. -/
public structure ChainGeometry where
  siteCount : ℕ
  localDim : ℕ
  blockLength : ℕ

/-- The number `N - R + 1` of contiguous blocks of `R` sites, i.e. the range
`k = 1, …, N - R + 1` of the block index of Eq. (8). -/
public def ChainGeometry.blockCount (g : ChainGeometry) : ℕ :=
  g.siteCount - g.blockLength + 1

/-- Dimension `d ^ (2 * R)` of the operator space `V_I` of Eq. (2) on a block of `R`
sites; it is independent of the total number of sites `N`. -/
public def ChainGeometry.blockOperatorDim (g : ChainGeometry) : ℕ :=
  g.localDim ^ (2 * g.blockLength)

/-- Eq. (2): the space `V_I` spanned by the products `P̂_i^{(α_i)}`, `i ∈ I`, has
dimension `d ^ (2 * m)` for `|I| = m`, i.e. `(d^2)^m` basis operators. -/
public theorem localOperatorSpaceDim_eq (d m : ℕ) : d ^ (2 * m) = (d ^ 2) ^ m := by
  rw [pow_mul]

/-- Eq. (8): the input of the reconstruction scheme consists of the
`(N - R + 1) * (d^2)^R` local expectation values of all products of basis operators
on all blocks of `R` contiguous sites. -/
public theorem localData_card (d N R : ℕ) :
    Fintype.card ((Fin (N - R + 1)) × (Fin R → Fin (d ^ 2))) =
      (N - R + 1) * (d ^ 2) ^ R := by
  simp [Fintype.card_prod]

/-- The block index range of Eq. (8) is bounded by `N + 1`. -/
public theorem blockCount_le_succ_siteCount (N R : ℕ) : N - R + 1 ≤ N + 1 :=
  Nat.succ_le_succ (Nat.sub_le N R)

/-- Eq. (8) again: the number of local data is at most `(N + 1) * (d^2)^R`, hence
linear in the system size `N` once `R` and `d` are fixed. -/
public theorem localData_card_le (d N R : ℕ) :
    (N - R + 1) * (d ^ 2) ^ R ≤ (N + 1) * (d ^ 2) ^ R :=
  Nat.mul_le_mul (blockCount_le_succ_siteCount N R) (le_refl _)

/-- Eq. (B1): a matrix product operator with bond dimension `D` and `d^2 = |ι|` basis
operators per site is parametrized by `N * (d^2 * D^2)` real numbers, i.e. linearly
many in the number of sites. -/
public theorem mpo_parameter_count (N D : ℕ) (ι : Type*) [Fintype ι] :
    (∑ _i : Fin N, Fintype.card ι * D * D) = N * (Fintype.card ι * D * D) := by
  simp [Finset.sum_const, Finset.card_univ]

/-! ### Local expectation values (Eq. (1), Eq. (3)–(4)) -/

/-- Eq. (1): expanding a reduction `ρ̂_k = ∑_α c_α P̂^{(α)}` in an orthonormal
operator basis — the Gram matrix being `⟨P̂^{(α)}, P̂^{(β)}⟩ = δ_{αβ}`, here rendered
by `gram` — the expansion coefficients are recovered from the expectation values
`tr[ρ̂_k P̂^{(β)}]`, written as the pairing `∑_α c_α ⟨P̂^{(α)}, P̂^{(β)}⟩`. -/
public theorem coefficient_eq_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (gram : ι → ι → ℝ)
    (horth : ∀ a b, gram a b = if a = b then (1 : ℝ) else 0) (b : ι) :
    (∑ a, c a * gram a b) = c b := by
  have hterm : ∀ a, c a * gram a b = if a = b then c a else 0 := by
    intro a
    rw [horth a b]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  calc (∑ a, c a * gram a b) = ∑ a, (if a = b then c a else 0) :=
        Finset.sum_congr rfl (fun a _ => hterm a)
    _ = c b := by
        rw [Finset.sum_ite_eq']
        simp

/-- Eq. (1) and Eq. (8): the local expectation values determine the reduction
uniquely — two coefficient vectors that produce the same expectation values coincide.
This is the statement that the `ρ̂_k` are "completely specified" by the local data. -/
public theorem reduction_determined_by_expectations {ι : Type*} [Fintype ι]
    [DecidableEq ι] (gram : ι → ι → ℝ)
    (horth : ∀ a b, gram a b = if a = b then (1 : ℝ) else 0) {c c' : ι → ℝ}
    (h : ∀ b, (∑ a, c a * gram a b) = (∑ a, c' a * gram a b)) : c = c' := by
  funext b
  rw [← coefficient_eq_expectation c gram horth b,
    ← coefficient_eq_expectation c' gram horth b]
  exact h b

/-- The map `E_{IJ}` of Eq. (3)–(4), factored through the reduction `Ô_{I∪J}`: the
functional `G` is the partial trace `tr_J [X̂ ·]` of Eq. (4) applied to the reduction
of `Ô` to `I ∪ J`. -/
public def EIJ {Op Red X Y : Type*} (reduction : Op → Red) (G : Red → X → Y) (O : Op) :
    X → Y :=
  fun x => G (reduction O) x

/-- Eq. (4): the map `E_{IJ}` depends only on the reduction `Ô_{I∪J}` of `Ô` to
`I ∪ J`, so two operators with the same reduction induce the same map. -/
public theorem EIJ_eq_of_reduction_eq {Op Red X Y : Type*} (reduction : Op → Red)
    (G : Red → X → Y) {O O' : Op} (h : reduction O = reduction O') :
    EIJ reduction G O = EIJ reduction G O' := by
  funext x
  exact congrFun (congrArg G h) x

/-! ### Invertibility and the reconstruction recursion (Theorem 1) -/

/-- Eq. (A5): the rank defect `dim ker φ` vanishes, because the two ranks occurring
in the rank–nullity bound coincide by the `(l,r)`-invertibility condition of
Definition 1. -/
public theorem rank_defect_vanishes (dimKer rk1 rk2 : ℕ)
    (hker : dimKer ≤ rk1 - rk2) (hinv : rk1 = rk2) : dimKer = 0 := by
  rw [hinv, Nat.sub_self] at hker
  exact Nat.le_zero.mp hker

/-- Eq. (A5)–(A6): if `φ` — the comparison map of Eq. (A4) — preserves differences
and has trivial kernel (`dim ker φ = 0`), then `φ (E(Ŷ)) = φ (E(X̂ Ŷ))` forces
`E(Ŷ) = E(X̂ Ŷ)`; this is the step that makes the recursion of Eq. (A2) well defined. -/
public theorem eq_of_map_eq_of_ker_trivial {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (φ : V → W) (hsub : ∀ a b, φ (a - b) = φ a - φ b)
    (hker : ∀ z, φ z = 0 → z = 0) {a b : V} (h : φ a = φ b) : a = b := by
  have hzero : φ (a - b) = 0 := by
    rw [hsub, h, sub_self]
  exact sub_eq_zero.mp (hker (a - b) hzero)

/-- Data-only record of a linear map `E` together with its Moore–Penrose
pseudoinverse `Ē`, the pair inverted in the recursion of Eq. (7)/(A2). -/
public structure PseudoInversePair (V W : Type*) where
  map : V → W
  pinv : W → V

/-- The Moore–Penrose condition used in Eq. (A2)–(A3): `Ē` is a right inverse of `E`
on the range of `E`, i.e. `E Ē E = E`. -/
public def PseudoInversePair.IsPenroseOnRange {V W : Type*} (p : PseudoInversePair V W) :
    Prop :=
  ∀ v : V, p.map (p.pinv (p.map v)) = p.map v

/-- `iterateMap f n v` is the `n`-fold iterate of `f` applied to `v`; it indexes the
backwards recursion of Eq. (7) over the sites `k = N - r, …, l + 1`. -/
public def iterateMap {V : Type*} (f : V → V) : ℕ → V → V
  | 0, v => v
  | n + 1, v => f (iterateMap f n v)

/-- Eq. (7)/(A2)–(A3): if `Ē` satisfies the Penrose condition `E Ē E = E`, then each
step `Ŷ_{k-1} = Ē (X̂_k Ŷ_k)` of the recursion preserves the value of `E`, and hence
so do all iterates over the chain `k = N - r, …, l + 1`. -/
public theorem pinv_iterate_consistent {V W : Type*} (p : PseudoInversePair V W)
    (h : p.IsPenroseOnRange) (v : V) :
    ∀ n : ℕ, p.map (iterateMap (fun x => p.pinv (p.map x)) n v) = p.map v := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show p.map ((fun x => p.pinv (p.map x))
        (iterateMap (fun x => p.pinv (p.map x)) n v)) = p.map v
      exact (h _).trans ih

/-- Theorem 1, Eq. (6)/(A1)/(A8): if the local replacement step of Eq. (7) leaves the
expectation value `F k = tr_N [X̂_1 ⋯ X̂_k Ŷ_k ρ̂]` invariant at every site
`k = l, …, m - 1`, then the global expectation value at `m` equals the local form at
`l`, i.e. `tr_N [X̂_1 ⋯ X̂_N ρ̂] = tr_N [X̂_1 ⋯ X̂_l Ŷ_l ρ̂]`. -/
public theorem expectation_eq_local_form {F : ℕ → ℝ} {l : ℕ}
    (hstep : ∀ k, l ≤ k → F (k + 1) = F k) {m : ℕ} (hm : l ≤ m) : F m = F l := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [hstep k hk, ih]

/-! ### Hilbert–Schmidt distance and error propagation (Eq. (9), Fig. 2) -/

/-- Scaling law of the Hilbert–Schmidt norm, `‖c A‖₂ = |c| ‖A‖₂`, obtained from
`tr ((c A)^2) = c^2 tr (A^2)` (so `‖A‖₂ = s` is written as `sqrt ((c * s)^2)`); it is
what makes the distance `D` of Eq. (9) scale invariant. -/
public theorem sqrt_scale (c s : ℝ) (hs : 0 ≤ s) :
    Real.sqrt ((c * s) ^ 2) = |c| * s := by
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hs]

/-- Hilbert–Schmidt norm `‖A‖₂ = sqrt (tr (A²))`; for the Hermitian operators of the
paper `A²` stands for `Aᴴ A`. This is the norm entering the definition of `D` below
Eq. (9). -/
public noncomputable def hsNorm {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  Real.sqrt (Matrix.trace (A * A))

/-- The Hilbert–Schmidt norm of the zero operator vanishes. -/
public theorem hsNorm_zero {n : Type*} [Fintype n] : hsNorm (0 : Matrix n n ℝ) = 0 := by
  simp [hsNorm, Matrix.trace]

/-- The renormalized Hilbert–Schmidt distance
`D(ρ̂, ρ̂_rec) = ‖ρ̂_rec - ρ̂‖₂ / ‖ρ̂‖₂` of the main text below Eq. (9), where `dev` is
the norm difference and `purity = ‖ρ̂‖₂` the natural scale of the state. -/
public noncomputable def hsDistance (dev purity : ℝ) : ℝ :=
  dev / purity

/-- `D(ρ̂, ρ̂) = 0`: the distance of a state to itself vanishes. -/
public theorem hsDistance_self (purity : ℝ) : hsDistance 0 purity = 0 := by
  unfold hsDistance
  simp

/-- With unit purity `‖ρ̂‖₂ = 1` the distance `D` of Eq. (9) reduces to the raw
Hilbert–Schmidt difference. -/
public theorem hsDistance_purity_one (dev : ℝ) : hsDistance dev 1 = dev := by
  unfold hsDistance
  simp

/-- Monotonicity of `D` of Eq. (9) in the norm difference, at fixed positive purity. -/
public theorem hsDistance_mono (dev dev' purity : ℝ) (hp : 0 < purity)
    (h : dev ≤ dev') : hsDistance dev purity ≤ hsDistance dev' purity := by
  unfold hsDistance
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos.mpr hp))

/-- Eq. (9) and Fig. 2: a bound `|dev| ≤ bound` on the Hilbert–Schmidt norm difference
yields the state-error bound `D ≤ bound / ‖ρ̂‖₂`. -/
public theorem hsDistance_le_of_abs_le (dev bound purity : ℝ) (hp : 0 < purity)
    (h : |dev| ≤ bound) : hsDistance dev purity ≤ bound / purity := by
  unfold hsDistance
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (abs_le.mp h).2 (le_of_lt (inv_pos.mpr hp))

/-- Sec. C and the remark below Eq. (8): errors on small singular values are amplified
by the inversion. If the singular value `sigma` drops below `dev / M`, the
reconstruction error exceeds `M`, so `1 / sigma` blows up as `sigma → 0`. -/
public theorem inverse_amplification (dev sigma M : ℝ) (hsigma : 0 < sigma)
    (h : M * sigma < dev) : M < dev / sigma := by
  rw [div_eq_mul_inv]
  have h1 : M * sigma * sigma⁻¹ < dev * sigma⁻¹ := mul_lt_mul_of_pos_right h (inv_pos.mpr hsigma)
  have h2 : M * sigma * sigma⁻¹ = M := by
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hsigma), mul_one]
  rwa [h2] at h1

/-- Fig. 2: a bound `dev ≤ (N - R + 1) * sigma` on the norm difference — the local
noise `sigma` accumulated over the `N - R + 1` blocks — gives the state-error bound
`D ≤ (N - R + 1) * sigma / ‖ρ̂‖₂`. -/
public theorem reconstruction_error_bound (g : ChainGeometry) (dev sigma purity : ℝ)
    (hp : 0 < purity) (hdev : dev ≤ (g.blockCount : ℝ) * sigma) :
    hsDistance dev purity ≤ ((g.blockCount : ℝ) * sigma) / purity := by
  unfold hsDistance
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hdev (le_of_lt (inv_pos.mpr hp))

/-- Fig. 2, second scaling law: the error bound of `reconstruction_error_bound` grows
at most linearly in the system size, since `N - R + 1 ≤ N + 1`. -/
public theorem reconstruction_error_bound_linear (N R : ℕ) (sigma purity : ℝ)
    (hsigma : 0 ≤ sigma) (hp : 0 < purity) :
    ((N - R + 1 : ℕ) : ℝ) * (sigma / purity) ≤
      ((N + 1 : ℕ) : ℝ) * (sigma / purity) := by
  have h1 : ((N - R + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (blockCount_le_succ_siteCount N R)
  have h2 : 0 ≤ sigma / purity := div_nonneg hsigma (le_of_lt hp)
  exact mul_le_mul_of_nonneg_right h1 h2

end QatlibQuantumMeasurement.Papers.ScalableQST12
