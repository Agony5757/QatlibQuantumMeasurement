module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import QatlibQuantumMeasurement.Papers.Ling08.CountLikelihood

@[expose] public section

/-!
# Tetrahedral instrument matrix, multinomial pattern accuracy, and `O(N^{-1/2})` scaling

Extension of `QatlibQuantumMeasurement.Papers.Ling08.CountLikelihood` formalizing the
mathematical, statistical, and sample-complexity model of A. Ling, A. Lamas-Linares, and
C. Kurtsiefer, *Accuracy of minimal and optimal qubit tomography for finite-length experiments*,
fixed edition `0807.0991v1`:

1. **Sec. II, Eq. (1) — Tetrahedral minimal-optimal polarimeter `I = B · S`**:
   - Regular tetrahedron specification (`IsRegularTetrahedron`) on four Bloch unit vectors `v j`,
     instantiated with Ling et al.'s explicit tetrahedron containing
     `b₁r = (1, √(1/3), √(2/3), 0)` (Sec. IV.A, p. 3).
   - `4 × 4` instrument matrix `B` and explicit inverse `B⁻¹` (`B * B⁻¹ = 1` and `B⁻¹ * B = 1`),
     giving exact linear reconstruction `S₀ = ∑_j I_j`, `S_k = 3 ∑_j v_{j,k} I_j`.
   - Positivity and normalization of the tetrahedral Born probabilities `p_j = (1 + v_j · s) / 4`.

2. **Sec. III — Single-qubit trace distance `D = (1/2) tr |ρ_a - ρ_e|`**:
   - Exact identity `(1/2) (qubitDensity s₁ - qubitDensity s₂).traceNorm = (1/2) ‖s₁ - s₂‖₂`.

3. **Sec. III, Eqs. (2)–(3) — Multinomial pattern multiplicities and expected trace distance**:
   - Count-pattern multiplicity theorem: the number of `N`-shot detector sequences `Fin N → D`
     having count pattern `k = (n₁, …, n_D)` (`∑ n_j = N`) equals `Nat.multinomial Finset.univ k`,
     satisfying `(∏ j, (k j)!) * c_k = N!` (p. 3: `c_k = N! / (n₁! n₂! n₃! n₄!)`).
   - Exact multinomial normalization `∑_{k ∈ piAntidiag univ N} c_k p_k = (∑_j p_j)^N = 1`.
   - Exact Eq. (3) identity: `D̃ = ∑_k c_k p_k D_k` equals the exact product-measure expectation
     over all `|D|^N` detector sequences.

4. **Secs. IV–V, Eq. (4) — Exact MSE, `O(N^{-1/2})` scaling, and finite-copy sample complexity**:
   - Unbiasedness `E[ŝ] = s` and exact mean-squared trace distance `E[D²] = (9 - ‖s‖²) / (4 N)`
     for the `N`-copy tetrahedral linear estimator (yielding `√(9/4) = 1.5 / √N` for unpolarized
     states and `√2 ≈ 1.414 / √N` for pure states, matching Table I's ordering and `c = 1/2`).
   - Rigorous finite-`N` upper bound `D̃ ≤ √((9 - ‖s‖²) / (4 N))` (`→ 0` at rate `N^{-1/2}`),
     universal bound `D̃ ≤ 3 / (2 √N)`, and explicit finite-copy sample-complexity threshold
     `N ≥ (9 - ‖s‖²) / (4 ε²) ⇒ D̃ ≤ ε`.
-/

namespace QatlibQuantumMeasurement.Papers.Ling08

open Finset Filter Topology Matrix

/-! ### Part 1: Tetrahedral instrument matrix `B` and exact linear inversion (Sec. II, Eq. (1)) -/

section TetrahedralInstrument

/-- Four Bloch unit vectors `v : Fin 4 → Fin 3 → ℝ` form a regular tetrahedron (minimal and
optimal single-qubit POVM frame, Sec. II & Fig. 1a) when `∑_j v_j = 0`, each `‖v_j‖² = 1`,
and `∑_j v_{j,k} v_{j,l} = (4/3) δ_{k,l}`. -/
public structure IsRegularTetrahedron (v : Fin 4 → Fin 3 → ℝ) : Prop where
  unit : ∀ j : Fin 4, ∑ k : Fin 3, v j k ^ 2 = 1
  zero_sum : ∀ k : Fin 3, ∑ j : Fin 4, v j k = 0
  isotropic : ∀ k l : Fin 3, ∑ j : Fin 4, v j k * v j l = if k = l then (4 / 3 : ℝ) else 0

/-- Ling et al.'s explicit regular tetrahedron containing `b₁r = (1, √(1/3), √(2/3), 0)`
from Sec. IV.A (p. 3) of `0807.0991v1`. -/
public noncomputable def lingTetrahedron : Fin 4 → Fin 3 → ℝ :=
  ![![Real.sqrt (1 / 3), Real.sqrt (2 / 3), 0],
    ![Real.sqrt (1 / 3), -Real.sqrt (2 / 3), 0],
    ![-Real.sqrt (1 / 3), 0, Real.sqrt (2 / 3)],
    ![-Real.sqrt (1 / 3), 0, -Real.sqrt (2 / 3)]]

/-- Verification that `lingTetrahedron` is a regular tetrahedron with pairwise inner product
`-1/3`. -/
public theorem lingTetrahedron_isRegular : IsRegularTetrahedron lingTetrahedron := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [lingTetrahedron, Fin.sum_univ_three] <;>
      field_simp [h3ne] <;> nlinarith [h2, h3]
  · intro k
    fin_cases k <;> simp [lingTetrahedron, Fin.sum_univ_four]
  · intro k l
    fin_cases k <;> fin_cases l <;>
      simp [lingTetrahedron, Fin.sum_univ_four] <;>
      field_simp [h3ne] <;> nlinarith [h2, h3]

/-- Pairwise Bloch inner products of `lingTetrahedron` equal `-1/3` for distinct vertices. -/
public theorem lingTetrahedron_inner_offdiag {i j : Fin 4} (hij : i ≠ j) :
    ∑ k : Fin 3, lingTetrahedron i k * lingTetrahedron j k = -(1 / 3 : ℝ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    (try exact absurd rfl hij) <;>
    simp [lingTetrahedron, Fin.sum_univ_three] <;>
    field_simp [h3ne] <;> nlinarith [h2, h3]

/-- The `4 × 4` tetrahedral instrument matrix `B` in `I = B · S` (Sec. II, Eq. (1)), with row `j`
equal to `(1/4, (1/4) v_{j,0}, (1/4) v_{j,1}, (1/4) v_{j,2})`. -/
public noncomputable def instrumentMatrix (v : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j col =>
    Fin.cases (1 / 4 : ℝ) (fun k => (1 / 4 : ℝ) * v j k) col

/-- Explicit inverse `B⁻¹` of the tetrahedral instrument matrix `B` (Sec. II, Eq. (1)):
row `0` sums the four detector frequencies and row `k + 1` computes `3 ∑_j v_{j,k} I_j`. -/
public def instrumentMatrixInv (v : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun row j =>
    Fin.cases (1 : ℝ) (fun k => 3 * v j k) row

/-- **Left-inverse identity for Eq. (1)**: `B⁻¹ * B = 1` for every regular tetrahedron. -/
public theorem instrumentMatrixInv_mul {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v) :
    instrumentMatrixInv v * instrumentMatrix v = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ ?_ r
  · refine Fin.cases ?_ ?_ c
    · simp [instrumentMatrix, instrumentMatrixInv]
    · intro k
      have h0 : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp only [instrumentMatrix, instrumentMatrixInv, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, one_mul, h0, ↓reduceIte]
      rw [← Finset.mul_sum, hv.zero_sum k, mul_zero]
  · intro k
    refine Fin.cases ?_ ?_ c
    · have h0 : k.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero k
      simp only [instrumentMatrix, instrumentMatrixInv, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, h0, ↓reduceIte]
      have hfac : ∑ j : Fin 4, 3 * v j k * (1 / 4 : ℝ) = (3 / 4 : ℝ) * ∑ j : Fin 4, v j k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hv.zero_sum k, mul_zero]
    · intro l
      simp only [instrumentMatrix, instrumentMatrixInv, Matrix.of_apply, Fin.cases_succ,
        Fin.succ_inj]
      have hfac : ∑ j : Fin 4, 3 * v j k * ((1 / 4 : ℝ) * v j l) =
          (3 / 4 : ℝ) * ∑ j : Fin 4, v j k * v j l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hv.isotropic k l]
      split_ifs <;> norm_num

/-- **Right-inverse identity for Eq. (1)**: `B * B⁻¹ = 1` for every regular tetrahedron. -/
public theorem instrumentMatrix_mul_inv {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v) :
    instrumentMatrix v * instrumentMatrixInv v = 1 :=
  mul_eq_one_comm.mp (instrumentMatrixInv_mul hv)

/-- Exact Stokes linear reconstruction from Eq. (1): `B⁻¹ *ᵥ (B *ᵥ S) = S`. -/
public theorem linear_reconstruction_exact {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v)
    (S : Fin 4 → ℝ) :
    (instrumentMatrixInv v).mulVec ((instrumentMatrix v).mulVec S) = S := by
  rw [Matrix.mulVec_mulVec, instrumentMatrixInv_mul hv, Matrix.one_mulVec]

/-- Tetrahedral Born probabilities `p_j(s) = (1 + v_j · s) / 4` obtained from `B · (1, s)`. -/
public noncomputable def tetraProb (v : Fin 4 → Fin 3 → ℝ) (s : Fin 3 → ℝ) (j : Fin 4) : ℝ :=
  (1 + ∑ k : Fin 3, v j k * s k) / 4

/-- `tetraProb` coincides with Eq. (1) `B *ᵥ (1, s)`. -/
public theorem instrumentMatrix_mulVec_stokes (v : Fin 4 → Fin 3 → ℝ) (s : Fin 3 → ℝ) (j : Fin 4) :
    (instrumentMatrix v).mulVec (Fin.cons 1 s) j = tetraProb v s j := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [instrumentMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Fin.cons_zero, Fin.cons_succ, mul_one, tetraProb]
  have hsum : ∑ i : Fin 3, (1 / 4 : ℝ) * v j i * s i = (1 / 4 : ℝ) * ∑ i : Fin 3, v j i * s i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

/-- Normalization of the tetrahedral Born probabilities: `∑_j p_j(s) = 1`. -/
public theorem sum_tetraProb_eq_one {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v)
    (s : Fin 3 → ℝ) : ∑ j : Fin 4, tetraProb v s j = 1 := by
  unfold tetraProb
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_comm]
  have hzero : ∑ k : Fin 3, ∑ j : Fin 4, v j k * s k = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, hv.zero_sum k, zero_mul]
  rw [hzero]
  norm_num

/-- Nonnegativity of the tetrahedral Born probabilities for every Bloch vector `‖s‖² ≤ 1`. -/
public theorem tetraProb_nonneg {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v)
    {s : Fin 3 → ℝ} (hs : ∑ k : Fin 3, s k ^ 2 ≤ 1) (j : Fin 4) :
    0 ≤ tetraProb v s j := by
  unfold tetraProb
  have hcs : (∑ k : Fin 3, v j k * s k) ^ 2 ≤
      (∑ k : Fin 3, v j k ^ 2) * (∑ k : Fin 3, s k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v j) s
  rw [hv.unit j, one_mul] at hcs
  have hbound : -(1 : ℝ) ≤ ∑ k : Fin 3, v j k * s k := by nlinarith
  linarith

/-- Exact recovery of the Bloch vector from tetrahedral probabilities: `3 ∑_j v_{j,k} p_j(s) = s_k`. -/
public theorem bloch_from_tetraProb {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v)
    (s : Fin 3 → ℝ) (k : Fin 3) :
    3 * ∑ j : Fin 4, v j k * tetraProb v s j = s k := by
  have hrec := congrFun (linear_reconstruction_exact hv (Fin.cons 1 s)) k.succ
  simp only [Fin.cons_succ] at hrec
  rw [← hrec, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← instrumentMatrix_mulVec_stokes v s j]
  simp [instrumentMatrixInv, mul_assoc]

end TetrahedralInstrument

/-! ### Part 2: Single-qubit trace distance `D = (1/2) tr |ρ_a - ρ_e| = (1/2) ‖s_a - s_e‖₂` -/

section QubitTraceDistance

/-- Single-qubit density matrix `ρ(s) = (1/2)(I + s₀ σ_x + s₁ σ_y + s₂ σ_z)`. -/
public noncomputable def qubitDensity (s : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 + s 2) / 2 : ℝ), (((s 0 : ℂ) - Complex.I * (s 1 : ℂ)) / 2);
     (((s 0 : ℂ) + Complex.I * (s 1 : ℂ)) / 2), ((1 - s 2) / 2 : ℝ)]

/-- **Exact single-qubit trace distance** (Sec. III, p. 2):
`D(ρ(s₁), ρ(s₂)) = (1/2) tr |ρ(s₁) - ρ(s₂)| = (1/2) √(∑_k (s₁ k - s₂ k)²)`. -/
public theorem qubit_traceDist_eq_half_blochDist (s₁ s₂ : Fin 3 → ℝ) :
    (1 / 2 : ℝ) * (qubitDensity s₁ - qubitDensity s₂).traceNorm =
      (1 / 2 : ℝ) * Real.sqrt (∑ k : Fin 3, (s₁ k - s₂ k) ^ 2) := by
  open scoped ComplexOrder MatrixOrder in
  set dx : ℝ := s₁ 0 - s₂ 0
  set dy : ℝ := s₁ 1 - s₂ 1
  set dz : ℝ := s₁ 2 - s₂ 2
  set r : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = dx ^ 2 + dy ^ 2 + dz ^ 2 := Real.sq_sqrt (by positivity)
  set Δ : Matrix (Fin 2) (Fin 2) ℂ := qubitDensity s₁ - qubitDensity s₂
  have hΔ_sq : Δᴴ * Δ = ((r / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (((r / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hsmul : ((r / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (((r / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (((r ^ 2 / 4 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      congr 1
      push_cast; ring
    rw [hsmul, hr_sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Δ, qubitDensity, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, dx, dy, dz] <;>
      (apply Complex.ext <;> simp [sq] <;> ring)
  have hsqrt : CFC.sqrt (Δᴴ * Δ) = ((r / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hnn : (0 : Matrix (Fin 2) (Fin 2) ℂ) ≤
        ((r / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact Matrix.PosSemidef.smul Matrix.PosSemidef.one
        (RCLike.nonneg_iff.mpr ⟨div_nonneg hr_nn (by norm_num), rfl⟩)
    exact CFC.sqrt_unique (hb := hnn) hΔ_sq.symm
  have htn : Δ.traceNorm = r := by
    unfold Matrix.traceNorm
    rw [hsqrt, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [htn]
  congr 1
  simp [r, dx, dy, dz, Fin.sum_univ_three, add_assoc]

end QubitTraceDistance

/-! ### Part 3: Multinomial multiplicities and Eq. (3) expected trace distance (Sec. III, Eqs. (2)–(3)) -/

section MultinomialModel

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Detector count vector `seqCounts data j = #{i : Fin N | data i = j}` of an `N`-shot sequence. -/
public def seqCounts {N : ℕ} (data : Fin N → D) (j : D) : ℕ :=
  (Finset.univ.filter fun i : Fin N => data i = j).card

/-- The counts of any `N`-shot sequence sum to `N`, hence belong to `Finset.piAntidiag univ N`. -/
public theorem sum_seqCounts {N : ℕ} (data : Fin N → D) :
    ∑ j : D, seqCounts data j = N := by
  unfold seqCounts
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset D)) (f := data) (fun _ _ => Finset.mem_univ _)
  simpa using hpart.symm

public theorem seqCounts_mem_piAntidiag {N : ℕ} (data : Fin N → D) :
    seqCounts data ∈ Finset.piAntidiag (Finset.univ : Finset D) N := by
  rw [Finset.mem_piAntidiag]
  exact ⟨sum_seqCounts data, fun j _ => Finset.mem_univ j⟩

/-- **Exact multinomial pattern multiplicity** (Sec. III, p. 3):
the number of `N`-shot detector sequences `Fin N → D` realizing a count pattern `k` with
`∑_j k j = N` is `c_k = Nat.multinomial Finset.univ k = N! / ∏_j (k j)!`. -/
public theorem card_fiber_seqCounts_eq_multinomial {N : ℕ} {k : D → ℕ}
    (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset D) N) :
    (Finset.univ.filter fun data : Fin N → D => seqCounts data = k).card =
      Nat.multinomial (Finset.univ : Finset D) k := by
  let poly : MvPolynomial D ℕ := (∑ j : D, MvPolynomial.X j) ^ N
  have hlhs : poly = ∑ data : Fin N → D,
      MvPolynomial.monomial (Finsupp.indicator (Finset.univ : Finset D)
        (fun j _ => seqCounts data j)) (1 : ℕ) := by
    dsimp only [poly]
    have hcard : N = (Finset.univ : Finset (Fin N)).card := by simp
    conv_lhs => rw [hcard]
    rw [← Finset.prod_const (b := ∑ j : D, (MvPolynomial.X j : MvPolynomial D ℕ))
      (s := (Finset.univ : Finset (Fin N))), Fintype.prod_sum]
    refine Finset.sum_congr rfl fun data _ => ?_
    rw [← MvPolynomial.prod_X_pow (seqCounts data) Finset.univ]
    rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin N)) data
      (fun j => (MvPolynomial.X j : MvPolynomial D ℕ))]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_const _
  have hrhs : poly = ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset D) N,
      MvPolynomial.monomial (Finsupp.indicator (Finset.univ : Finset D)
        (fun j _ => m j)) (Nat.multinomial (Finset.univ : Finset D) m) := by
    dsimp only [poly]
    rw [Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset D)
      (fun j => (MvPolynomial.X j : MvPolynomial D ℕ)) N]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.prod_X_pow m Finset.univ]
    have hC : (Nat.multinomial (Finset.univ : Finset D) m : MvPolynomial D ℕ) =
        MvPolynomial.C (Nat.multinomial (Finset.univ : Finset D) m) := by simp
    rw [hC, MvPolynomial.C_mul_monomial, mul_one]
  set target : D →₀ ℕ := Finsupp.indicator (Finset.univ : Finset D) (fun j _ => k j)
  have hind_inj : ∀ a b : D → ℕ,
      Finsupp.indicator (Finset.univ : Finset D) (fun j _ => a j) =
      Finsupp.indicator (Finset.univ : Finset D) (fun j _ => b j) ↔ a = b := by
    intro a b
    constructor
    · intro h
      funext j
      have hj := DFunLike.congr_fun h j
      simpa [Finsupp.indicator_apply] using hj
    · rintro rfl; rfl
  have hcoeff_eq := congrArg (fun p : MvPolynomial D ℕ => p.coeff target) (hlhs.symm.trans hrhs)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, target, hind_inj] at hcoeff_eq
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd hk h)] at hcoeff_eq
  simpa [Finset.sum_boole] using hcoeff_eq

/-- Explicit factorial relation `c_k * ∏_j (k j)! = N!` (p. 3: `c_k = N! / (n₁! n₂! n₃! n₄!)`). -/
public theorem multinomial_mul_prod_factorial {N : ℕ} {k : D → ℕ}
    (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset D) N) :
    (∏ j : D, (k j).factorial) * Nat.multinomial (Finset.univ : Finset D) k = N.factorial := by
  have hsum : ∑ j : D, k j = N := (Finset.mem_piAntidiag.mp hk).1
  simpa [hsum] using Nat.multinomial_spec (Finset.univ : Finset D) k

/-- Multinomial probability normalization: `∑_k c_k p_k = (∑_j p_j)^N`. -/
public theorem sum_multinomial_prob {N : ℕ} (p : D → ℝ) :
    ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset D) N,
      (Nat.multinomial (Finset.univ : Finset D) k : ℝ) * (∏ j : D, p j ^ k j) =
      (∑ j : D, p j) ^ N :=
  (Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset D) p N).symm

/-- **Eq. (3) of `0807.0991v1`** (p. 3): for any count-dependent loss `loss` (in particular the
reconstructed trace distance `D_k`), the exact expectation over all `|D|^N` measurement sequences
equals the multinomial pattern sum `D̃ = ∑_k c_k p_k D_k`. -/
public theorem expected_loss_eq_multinomial_sum {N : ℕ} (p : D → ℝ) (loss : (D → ℕ) → ℝ) :
    ∑ data : Fin N → D, (∏ i : Fin N, p (data i)) * loss (seqCounts data) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset D) N,
        (Nat.multinomial (Finset.univ : Finset D) k : ℝ) *
          (∏ j : D, p j ^ k j) * loss k := by
  have hgroup :
      ∑ data : Fin N → D, (∏ i : Fin N, p (data i)) * loss (seqCounts data) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset D) N,
        ∑ data ∈ Finset.univ.filter (fun data : Fin N → D => seqCounts data = k),
          (∏ i : Fin N, p (data i)) * loss (seqCounts data) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun data _ => seqCounts_mem_piAntidiag data)]
  rw [hgroup]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hconst : ∀ data ∈ Finset.univ.filter (fun data : Fin N → D => seqCounts data = k),
      (∏ i : Fin N, p (data i)) * loss (seqCounts data) = (∏ j : D, p j ^ k j) * loss k := by
    intro data hdata
    have heq : seqCounts data = k := (Finset.mem_filter.mp hdata).2
    rw [sequence_likelihood_eq_counts p data]
    change (∏ j : D, p j ^ seqCounts data j) * loss (seqCounts data) = _
    rw [heq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_fiber_seqCounts_eq_multinomial hk, mul_assoc]

end MultinomialModel

/-! ### Part 4: Exact MSE, `O(N^{-1/2})` scaling (Eq. (4)), and sample complexity (Secs. IV–V) -/

section ScalingAndSampleComplexity

/-- Linear-inversion Bloch estimate `ŝ_k(c) = (3 / N) ∑_j v_{j,k} c_j` from count pattern `c`
(combining Eq. (1) with empirical frequencies `I_j = c_j / N`). -/
public noncomputable def linearBlochEst (v : Fin 4 → Fin 3 → ℝ) (N : ℕ) (c : Fin 4 → ℕ)
    (k : Fin 3) : ℝ :=
  (3 / (N : ℝ)) * ∑ j : Fin 4, v j k * (c j : ℝ)

/-- Pattern trace distance `D_k = (1/2) ‖ŝ(k) - s‖₂` for count pattern `k`. -/
public noncomputable def patternTraceDist (v : Fin 4 → Fin 3 → ℝ) (s : Fin 3 → ℝ) (N : ℕ)
    (c : Fin 4 → ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (∑ k : Fin 3, (linearBlochEst v N c k - s k) ^ 2)

/-- Expected average trace distance `D̃ = ∑_k c_k p_k D_k` (Sec. III, Eq. (3)) for the
four-detector tetrahedral polarimeter. -/
public noncomputable def expectedTraceDist (v : Fin 4 → Fin 3 → ℝ) (s : Fin 3 → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N,
    (Nat.multinomial (Finset.univ : Finset (Fin 4)) k : ℝ) *
      (∏ j : Fin 4, tetraProb v s j ^ k j) * patternTraceDist v s N k

/-- Expected squared trace distance `E[D²] = ∑_k c_k p_k D_k²`. -/
public noncomputable def expectedSqTraceDist (v : Fin 4 → Fin 3 → ℝ) (s : Fin 3 → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N,
    (Nat.multinomial (Finset.univ : Finset (Fin 4)) k : ℝ) *
      (∏ j : Fin 4, tetraProb v s j ^ k j) * patternTraceDist v s N k ^ 2

private lemma linearBlochEst_seqCounts (v : Fin 4 → Fin 3 → ℝ) (s : Fin 3 → ℝ)
    {N : ℕ} (hN : 0 < N) (data : Fin N → Fin 4) (k : Fin 3) :
    linearBlochEst v N (seqCounts data) k - s k =
      (1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_v : ∑ m : Fin N, v (data m) k = ∑ j : Fin 4, v j k * (seqCounts data j : ℝ) := by
    rw [← Finset.sum_fiberwise' (Finset.univ : Finset (Fin N)) data (fun j => v j k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold linearBlochEst
  field_simp [hNne]

private lemma single_shot_mean_zero {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v)
    (s : Fin 3 → ℝ) (k : Fin 3) :
    ∑ j : Fin 4, tetraProb v s j * (3 * v j k - s k) = 0 := by
  have h1 : ∑ j : Fin 4, tetraProb v s j * (3 * v j k - s k) =
      3 * (∑ j : Fin 4, v j k * tetraProb v s j) - (∑ j : Fin 4, tetraProb v s j) * s k := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, bloch_from_tetraProb hv s k, sum_tetraProb_eq_one hv s, one_mul, sub_self]

private lemma single_shot_total_var {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v)
    (s : Fin 3 → ℝ) :
    ∑ k : Fin 3, ∑ j : Fin 4, tetraProb v s j * (3 * v j k - s k) ^ 2 =
      9 - ∑ k : Fin 3, s k ^ 2 := by
  have hinner : ∀ k : Fin 3,
      ∑ j : Fin 4, tetraProb v s j * (3 * v j k - s k) ^ 2 =
        9 * (∑ j : Fin 4, tetraProb v s j * v j k ^ 2) - s k ^ 2 := by
    intro k
    have hexp : ∑ j : Fin 4, tetraProb v s j * (3 * v j k - s k) ^ 2 =
        9 * (∑ j : Fin 4, tetraProb v s j * v j k ^ 2) -
        2 * s k * (3 * ∑ j : Fin 4, v j k * tetraProb v s j) +
        (∑ j : Fin 4, tetraProb v s j) * s k ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, bloch_from_tetraProb hv s k, sum_tetraProb_eq_one hv s]
    ring
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hsum_unit : ∑ j : Fin 4, ∑ k : Fin 3, tetraProb v s j * v j k ^ 2 = 1 := by
    have hc : ∀ j : Fin 4, ∑ k : Fin 3, tetraProb v s j * v j k ^ 2 = tetraProb v s j := by
      intro j
      rw [← Finset.mul_sum, hv.unit j, mul_one]
    simp_rw [hc]
    exact sum_tetraProb_eq_one hv s
  rw [hsum_unit, mul_one]

private lemma prod_expect_single {N : ℕ} (p f : Fin 4 → ℝ) (hp : ∑ j : Fin 4, p j = 1)
    (m : Fin N) :
    ∑ data : Fin N → Fin 4, (∏ i : Fin N, p (data i)) * f (data m) =
      ∑ j : Fin 4, p j * f j := by
  let g : Fin N → Fin 4 → ℝ := fun i j => if i = m then p j * f j else p j
  have hprod : ∀ data : Fin N → Fin 4,
      (∏ i : Fin N, p (data i)) * f (data m) = ∏ i : Fin N, g i (data i) := by
    intro data
    rw [← Finset.mul_prod_erase Finset.univ (fun i => p (data i)) (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun i => g i (data i)) (Finset.mem_univ m)]
    have hhead : p (data m) * f (data m) = g m (data m) := by simp [g]
    have htail : ∏ i ∈ Finset.univ.erase m, p (data i) =
        ∏ i ∈ Finset.univ.erase m, g i (data i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ m := (Finset.mem_erase.mp hi).1
      simp [g, hne]
    rw [htail, ← hhead]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ (fun i => ∑ j : Fin 4, g i j)
    (Finset.mem_univ m)]
  have hhead : ∑ j : Fin 4, g m j = ∑ j : Fin 4, p j * f j := by simp [g]
  have htail : ∏ i ∈ Finset.univ.erase m, ∑ j : Fin 4, g i j = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ m := (Finset.mem_erase.mp hi).1
    simp [g, hne, hp]
  rw [hhead, htail, mul_one]

private lemma prod_expect_pair_ne {N : ℕ} (p f : Fin 4 → ℝ) (hp : ∑ j : Fin 4, p j = 1)
    {m₁ m₂ : Fin N} (hne : m₁ ≠ m₂) :
    ∑ data : Fin N → Fin 4, (∏ i : Fin N, p (data i)) * (f (data m₁) * f (data m₂)) =
      (∑ j : Fin 4, p j * f j) * (∑ j : Fin 4, p j * f j) := by
  let g : Fin N → Fin 4 → ℝ := fun i j =>
    if i = m₁ ∨ i = m₂ then p j * f j else p j
  have hprod : ∀ data : Fin N → Fin 4,
      (∏ i : Fin N, p (data i)) * (f (data m₁) * f (data m₂)) = ∏ i : Fin N, g i (data i) := by
    intro data
    rw [← Finset.mul_prod_erase Finset.univ (fun i => p (data i)) (Finset.mem_univ m₁),
      ← Finset.mul_prod_erase (Finset.univ.erase m₁) (fun i => p (data i))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩),
      ← Finset.mul_prod_erase Finset.univ (fun i => g i (data i)) (Finset.mem_univ m₁),
      ← Finset.mul_prod_erase (Finset.univ.erase m₁) (fun i => g i (data i))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩)]
    have h1 : g m₁ (data m₁) = p (data m₁) * f (data m₁) := by simp [g]
    have h2 : g m₂ (data m₂) = p (data m₂) * f (data m₂) := by simp [g]
    have hrest : ∏ i ∈ (Finset.univ.erase m₁).erase m₂, p (data i) =
        ∏ i ∈ (Finset.univ.erase m₁).erase m₂, g i (data i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi2 : i ≠ m₂ := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [g, hi1, hi2]
    rw [h1, h2, hrest]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum g,
    ← Finset.mul_prod_erase Finset.univ (fun i => ∑ j : Fin 4, g i j) (Finset.mem_univ m₁),
    ← Finset.mul_prod_erase (Finset.univ.erase m₁) (fun i => ∑ j : Fin 4, g i j)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩)]
  have h1 : ∑ j : Fin 4, g m₁ j = ∑ j : Fin 4, p j * f j := by simp [g]
  have h2 : ∑ j : Fin 4, g m₂ j = ∑ j : Fin 4, p j * f j := by simp [g]
  have hrest : ∏ i ∈ (Finset.univ.erase m₁).erase m₂, ∑ j : Fin 4, g i j = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hi2 : i ≠ m₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [g, hi1, hi2, hp]
  rw [h1, h2, hrest, mul_one]

/-- **Unbiasedness of the tetrahedral linear estimator**:
`E[ŝ_k] = s_k` for every `N ≥ 1` and every Bloch vector `s`. -/
public theorem expected_linearBlochEst_eq {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v)
    (s : Fin 3 → ℝ) {N : ℕ} (hN : 0 < N) (k : Fin 3) :
    ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N,
      (Nat.multinomial (Finset.univ : Finset (Fin 4)) c : ℝ) *
        (∏ j : Fin 4, tetraProb v s j ^ c j) * linearBlochEst v N c k = s k := by
  have hp1 : ∑ j : Fin 4, tetraProb v s j = 1 := sum_tetraProb_eq_one hv s
  have hdiff :
      ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N,
        (Nat.multinomial (Finset.univ : Finset (Fin 4)) c : ℝ) *
          (∏ j : Fin 4, tetraProb v s j ^ c j) * (linearBlochEst v N c k - s k) = 0 := by
    rw [← expected_loss_eq_multinomial_sum (tetraProb v s) (fun c => linearBlochEst v N c k - s k)]
    simp_rw [linearBlochEst_seqCounts v s hN]
    have hswap : ∑ data : Fin N → Fin 4,
        (∏ i : Fin N, tetraProb v s (data i)) *
          ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k)) =
        (1 / (N : ℝ)) * ∑ m : Fin N,
          ∑ data : Fin N → Fin 4,
            (∏ i : Fin N, tetraProb v s (data i)) * (3 * v (data m) k - s k) := by
      calc ∑ data : Fin N → Fin 4,
              (∏ i : Fin N, tetraProb v s (data i)) *
                ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k))
          = ∑ data : Fin N → Fin 4,
              ∑ m : Fin N,
                (1 / (N : ℝ)) * ((∏ i : Fin N, tetraProb v s (data i)) * (3 * v (data m) k - s k)) := by
            refine Finset.sum_congr rfl fun data _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : Fin N, ∑ data : Fin N → Fin 4,
              (1 / (N : ℝ)) * ((∏ i : Fin N, tetraProb v s (data i)) * (3 * v (data m) k - s k)) :=
            Finset.sum_comm
        _ = (1 / (N : ℝ)) * ∑ m : Fin N, ∑ data : Fin N → Fin 4,
              (∏ i : Fin N, tetraProb v s (data i)) * (3 * v (data m) k - s k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
    rw [hswap]
    have hzero : ∀ m : Fin N,
        ∑ data : Fin N → Fin 4,
          (∏ i : Fin N, tetraProb v s (data i)) * (3 * v (data m) k - s k) = 0 := fun m => by
      rw [prod_expect_single (tetraProb v s) (fun j => 3 * v j k - s k) hp1 m]
      exact single_shot_mean_zero hv s k
    simp [hzero]
  have hsplit :
      ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N,
        (Nat.multinomial (Finset.univ : Finset (Fin 4)) c : ℝ) *
          (∏ j : Fin 4, tetraProb v s j ^ c j) * (linearBlochEst v N c k - s k) =
      (∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N,
        (Nat.multinomial (Finset.univ : Finset (Fin 4)) c : ℝ) *
          (∏ j : Fin 4, tetraProb v s j ^ c j) * linearBlochEst v N c k) -
      (∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N,
        (Nat.multinomial (Finset.univ : Finset (Fin 4)) c : ℝ) *
          (∏ j : Fin 4, tetraProb v s j ^ c j)) * s k := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hsplit, sum_multinomial_prob, hp1, one_pow, one_mul] at hdiff
  linarith

/-- **Exact expected squared trace distance** for `N`-copy tetrahedral tomography (Secs. III–IV):
`E[D²] = (9 - ‖s‖²) / (4 N)` for every `N ≥ 1` and every Bloch vector `s`. -/
public theorem expectedSqTraceDist_eq {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v)
    (s : Fin 3 → ℝ) {N : ℕ} (hN : 0 < N) :
    expectedSqTraceDist v s N = (9 - ∑ k : Fin 3, s k ^ 2) / (4 * (N : ℝ)) := by
  have hp1 : ∑ j : Fin 4, tetraProb v s j = 1 := sum_tetraProb_eq_one hv s
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold expectedSqTraceDist
  rw [← expected_loss_eq_multinomial_sum (tetraProb v s) (fun c => patternTraceDist v s N c ^ 2)]
  have hDsq : ∀ data : Fin N → Fin 4,
      patternTraceDist v s N (seqCounts data) ^ 2 =
        (1 / 4 : ℝ) * ∑ k : Fin 3, (linearBlochEst v N (seqCounts data) k - s k) ^ 2 := by
    intro data
    unfold patternTraceDist
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    ring
  simp_rw [hDsq, linearBlochEst_seqCounts v s hN]
  have hcoord : ∀ k : Fin 3,
      ∑ data : Fin N → Fin 4, (∏ i : Fin N, tetraProb v s (data i)) *
        ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k)) ^ 2 =
      (1 / (N : ℝ)) * ∑ j : Fin 4, tetraProb v s j * (3 * v j k - s k) ^ 2 := by
    intro k
    let f : Fin 4 → ℝ := fun j => 3 * v j k - s k
    have hexp : ∀ data : Fin N → Fin 4,
        (∏ i : Fin N, tetraProb v s (data i)) *
          ((1 / (N : ℝ)) * ∑ m : Fin N, f (data m)) ^ 2 =
        (1 / (N : ℝ) ^ 2) * ∑ m₁ : Fin N, ∑ m₂ : Fin N,
          (∏ i : Fin N, tetraProb v s (data i)) * (f (data m₁) * f (data m₂)) := by
      intro data
      rw [mul_pow, sq (∑ m : Fin N, f (data m)), Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => by ring
    have hsum_exp :
        ∑ data : Fin N → Fin 4, (∏ i : Fin N, tetraProb v s (data i)) *
          ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k)) ^ 2 =
        ∑ data : Fin N → Fin 4,
          (1 / (N : ℝ) ^ 2) * ∑ m₁ : Fin N, ∑ m₂ : Fin N,
            (∏ i : Fin N, tetraProb v s (data i)) * (f (data m₁) * f (data m₂)) :=
      Finset.sum_congr rfl fun data _ => hexp data
    rw [hsum_exp, ← Finset.mul_sum, Finset.sum_comm]
    have hinner_m : ∀ m₁ : Fin N,
        ∑ data : Fin N → Fin 4, ∑ m₂ : Fin N,
          (∏ i : Fin N, tetraProb v s (data i)) * (f (data m₁) * f (data m₂)) =
        ∑ j : Fin 4, tetraProb v s j * f j ^ 2 := by
      intro m₁
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single m₁]
      · have hsq : ∀ data : Fin N → Fin 4, f (data m₁) * f (data m₁) = f (data m₁) ^ 2 :=
          fun _ => (sq _).symm
        simp_rw [hsq]
        exact prod_expect_single (tetraProb v s) (fun j => f j ^ 2) hp1 m₁
      · intro m₂ _ hne
        rw [prod_expect_pair_ne (tetraProb v s) f hp1 hne.symm, single_shot_mean_zero hv s k,
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ m₁) h
    have hsum_m : ∑ m₁ : Fin N, ∑ data : Fin N → Fin 4, ∑ m₂ : Fin N,
        (∏ i : Fin N, tetraProb v s (data i)) * (f (data m₁) * f (data m₂)) =
        ∑ _m₁ : Fin N, ∑ j : Fin 4, tetraProb v s j * f j ^ 2 :=
      Finset.sum_congr rfl fun m₁ _ => hinner_m m₁
    rw [hsum_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNne]
    rfl
  have houter :
      ∑ data : Fin N → Fin 4,
        (∏ i : Fin N, tetraProb v s (data i)) *
          ((1 / 4 : ℝ) * ∑ k : Fin 3,
            ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k)) ^ 2) =
      (1 / 4 : ℝ) * ∑ k : Fin 3,
        ∑ data : Fin N → Fin 4, (∏ i : Fin N, tetraProb v s (data i)) *
          ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k)) ^ 2 := by
    calc ∑ data : Fin N → Fin 4,
            (∏ i : Fin N, tetraProb v s (data i)) *
              ((1 / 4 : ℝ) * ∑ k : Fin 3,
                ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k)) ^ 2)
        = ∑ data : Fin N → Fin 4, ∑ k : Fin 3,
            (1 / 4 : ℝ) * ((∏ i : Fin N, tetraProb v s (data i)) *
              ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k)) ^ 2) := by
          refine Finset.sum_congr rfl fun data _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin 3, ∑ data : Fin N → Fin 4,
            (1 / 4 : ℝ) * ((∏ i : Fin N, tetraProb v s (data i)) *
              ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k)) ^ 2) :=
          Finset.sum_comm
      _ = (1 / 4 : ℝ) * ∑ k : Fin 3, ∑ data : Fin N → Fin 4,
            (∏ i : Fin N, tetraProb v s (data i)) *
              ((1 / (N : ℝ)) * ∑ m : Fin N, (3 * v (data m) k - s k)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [houter]
  simp_rw [hcoord]
  rw [← Finset.mul_sum, single_shot_total_var hv s]
  ring

/-- **Rigorous `O(N^{-1/2})` upper bound on expected trace distance** (Sec. IV.B, Eq. (4)):
for every regular tetrahedron, every Bloch vector `‖s‖² ≤ 1`, and every `N ≥ 1`,
`D̃ ≤ √((9 - ‖s‖²) / (4 N))`. -/
public theorem expectedTraceDist_le_sqrt_mse {v : Fin 4 → Fin 3 → ℝ} (hv : IsRegularTetrahedron v)
    {s : Fin 3 → ℝ} (hs : ∑ k : Fin 3, s k ^ 2 ≤ 1) {N : ℕ} (hN : 0 < N) :
    expectedTraceDist v s N ≤ Real.sqrt ((9 - ∑ k : Fin 3, s k ^ 2) / (4 * (N : ℝ))) := by
  have hp1 : ∑ j : Fin 4, tetraProb v s j = 1 := sum_tetraProb_eq_one hv s
  have hp_nn : ∀ j : Fin 4, 0 ≤ tetraProb v s j := tetraProb_nonneg hv hs
  set S := Finset.piAntidiag (Finset.univ : Finset (Fin 4)) N
  let w : (Fin 4 → ℕ) → ℝ := fun c =>
    (Nat.multinomial (Finset.univ : Finset (Fin 4)) c : ℝ) *
      (∏ j : Fin 4, tetraProb v s j ^ c j)
  have hw_nn : ∀ c, 0 ≤ w c := fun c =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hp_nn j) _)
  have hw_sum : ∑ c ∈ S, w c = 1 := by
    simpa [S, w, hp1] using sum_multinomial_prob (N := N) (tetraProb v s)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun c => Real.sqrt (w c))
    (fun c => Real.sqrt (w c) * patternTraceDist v s N c)
  have hlhs : ∑ c ∈ S, Real.sqrt (w c) * (Real.sqrt (w c) * patternTraceDist v s N c) =
      expectedTraceDist v s N := by
    unfold expectedTraceDist
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw_nn c)]
  have hrhs1 : ∑ c ∈ S, Real.sqrt (w c) ^ 2 = 1 := by
    rw [← hw_sum]
    exact Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hw_nn c)
  have hrhs2 : ∑ c ∈ S, (Real.sqrt (w c) * patternTraceDist v s N c) ^ 2 =
      expectedSqTraceDist v s N := by
    unfold expectedSqTraceDist
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw_nn c)]
  rw [hlhs, hrhs1, hrhs2, one_mul, expectedSqTraceDist_eq hv s hN] at hcs
  have hD_nn : 0 ≤ expectedTraceDist v s N :=
    Finset.sum_nonneg fun c _ => mul_nonneg (hw_nn c)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  exact (Real.le_sqrt hD_nn (by
    have : 0 ≤ 9 - ∑ k : Fin 3, s k ^ 2 := by linarith
    positivity)).mpr hcs

/-- Universal state-independent `N^{-1/2}` upper bound: `D̃ ≤ 3 / (2 √N)` for every qubit state. -/
public theorem expectedTraceDist_le_three_div_two_sqrt {v : Fin 4 → Fin 3 → ℝ}
    (hv : IsRegularTetrahedron v) {s : Fin 3 → ℝ} (hs : ∑ k : Fin 3, s k ^ 2 ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    expectedTraceDist v s N ≤ 3 / (2 * Real.sqrt (N : ℝ)) := by
  have h1 := expectedTraceDist_le_sqrt_mse hv hs hN
  have h2 : (9 - ∑ k : Fin 3, s k ^ 2) / (4 * (N : ℝ)) ≤ 9 / (4 * (N : ℝ)) := by
    have hsum_nn : 0 ≤ ∑ k : Fin 3, s k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h3 : Real.sqrt (9 / (4 * (N : ℝ))) = 3 / (2 * Real.sqrt (N : ℝ)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9, h4]
  exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq h3)

/-- Pure-state `N^{-1/2}` upper bound (Table I): when `‖s‖² = 1`, `D̃ ≤ √2 / √N`. -/
public theorem expectedTraceDist_pure_le {v : Fin 4 → Fin 3 → ℝ}
    (hv : IsRegularTetrahedron v) {s : Fin 3 → ℝ} (hpure : ∑ k : Fin 3, s k ^ 2 = 1)
    {N : ℕ} (hN : 0 < N) :
    expectedTraceDist v s N ≤ Real.sqrt 2 / Real.sqrt (N : ℝ) := by
  have h1 := expectedTraceDist_le_sqrt_mse hv hpure.le hN
  rw [hpure] at h1
  have h2 : (9 - 1 : ℝ) / (4 * (N : ℝ)) = 2 / (N : ℝ) := by ring
  rw [h2, Real.sqrt_div (by norm_num)] at h1
  exact h1

/-- **Asymptotic consistency (`N → ∞`)** (Sec. III & IV.B, Eq. (4)):
`D̃(N) → 0` as `N → ∞` for every qubit state `‖s‖² ≤ 1`. -/
public theorem expectedTraceDist_tendsto_zero {v : Fin 4 → Fin 3 → ℝ}
    (hv : IsRegularTetrahedron v) {s : Fin 3 → ℝ} (hs : ∑ k : Fin 3, s k ^ 2 ≤ 1) :
    Tendsto (fun N : ℕ => expectedTraceDist v s N) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => 3 / (2 * Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2sqrt : Tendsto (fun N : ℕ => 2 * Real.sqrt (N : ℝ)) atTop atTop :=
      hsqrt.const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop h2sqrt
  refine squeeze_zero' ?_ ?_ hlim
  · refine Filter.Eventually.of_forall fun N => ?_
    refine Finset.sum_nonneg fun c _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun j _ => pow_nonneg (tetraProb_nonneg hv hs j) _))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact expectedTraceDist_le_three_div_two_sqrt hv hs (Nat.pos_of_ne_zero (by omega))

/-- **Finite-copy sample-complexity bound** (Secs. I, IV–V):
to guarantee expected trace distance `D̃ ≤ ε` for any target accuracy `ε > 0`, it suffices to
detect `N ≥ (9 - ‖s‖²) / (4 ε²)` copies (in particular `N ≥ 9 / (4 ε²)` uniformly over all
qubit states). -/
public theorem sample_complexity_tetrahedral {v : Fin 4 → Fin 3 → ℝ}
    (hv : IsRegularTetrahedron v) {s : Fin 3 → ℝ} (hs : ∑ k : Fin 3, s k ^ 2 ≤ 1)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : (9 - ∑ k : Fin 3, s k ^ 2) / (4 * ε ^ 2) ≤ (N : ℝ)) :
    expectedTraceDist v s N ≤ ε := by
  have hnum_pos : 0 < 9 - ∑ k : Fin 3, s k ^ 2 := by linarith
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  have h1 := expectedTraceDist_le_sqrt_mse hv hs hN_pos
  have hle : (9 - ∑ k : Fin 3, s k ^ 2) / (4 * (N : ℝ)) ≤ ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (by positivity : 0 < 4 * ε ^ 2)).mp hN
    linarith
  calc expectedTraceDist v s N
      ≤ Real.sqrt ((9 - ∑ k : Fin 3, s k ^ 2) / (4 * (N : ℝ))) := h1
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hle
    _ = ε := Real.sqrt_sq hε.le

/-- Multi-qubit parameter-normalized trace distance `D̃_n = D̃ / (2^{2n} - 1)` (Sec. V, p. 4),
with `3` free parameters for one qubit (`n = 1`) and `15` for two qubits (`n = 2`). -/
public noncomputable def normalizedMultiQubitTraceDist (n : ℕ) (D : ℝ) : ℝ :=
  D / ((2 ^ (2 * n) - 1 : ℕ) : ℝ)

public theorem normalizedMultiQubitTraceDist_one_two (D : ℝ) :
    normalizedMultiQubitTraceDist 1 D = D / 3 ∧
    normalizedMultiQubitTraceDist 2 D = D / 15 := by
  unfold normalizedMultiQubitTraceDist
  norm_num

end ScalingAndSampleComplexity

end QatlibQuantumMeasurement.Papers.Ling08

end