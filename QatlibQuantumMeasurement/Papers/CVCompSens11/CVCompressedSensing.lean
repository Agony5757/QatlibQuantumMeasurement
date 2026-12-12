module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Algebraic core of continuous-variable quantum compressed sensing

Formalized algebraic skeleton of M. Ohliger, V. Nesme, D. Gross and J. Eisert,
*Continuous-variable quantum compressed sensing*, arXiv:1111.0853v1 (fixed edition
1111.0853v1, PDF SHA-256 51c78deda677bca608fd958e984ce2051643eea50ecae9512844c72186157094).

The file records the inequalities on which the paper's argument rests: the sampling
operator (1) of Section 2, the tight-frame identities (3) and (4), the Schatten-norm
bounds behind the trace-minimization program (2), the certificate conditions (5) and
the large-deviation bounds (10)-(19) of Sections 2.2 and 3.1.
-/

namespace QatlibQuantumMeasurement.Papers.CVCompSens11

/-! ## Dimension data of a truncated-Fock instance -/

/-- Dimension data of a truncated-Fock compressed-sensing instance: Hilbert-space
dimension `n`, number `m` of measurement settings, and rank cut-off `r`
(Section 2 of 1111.0853v1). -/
public structure DimData where
  n : ℕ
  m : ℕ
  r : ℕ

/-- The Hilbert-space dimension `n` of the instance, as a real number. -/
public noncomputable def DimData.nR (D : DimData) : ℝ := (D.n : ℝ)

/-- The number of measurement settings `m` of the instance, as a real number. -/
public noncomputable def DimData.mR (D : DimData) : ℝ := (D.m : ℝ)

/-- The rank cut-off `r` of the instance, as a real number. -/
public noncomputable def DimData.rR (D : DimData) : ℝ := (D.r : ℝ)

/-- The scale `√r` of the rank-`r` cone inequality `‖X‖₁ ≤ √r ‖X‖₂`. -/
public noncomputable def rankScale (r : ℕ) : ℝ := Real.sqrt (r : ℝ)

/-- `√r` is positive for every positive rank cut-off. -/
public theorem rankScale_pos {r : ℕ} (hr : 0 < r) : 0 < rankScale r := by
  simp only [rankScale]
  exact Real.sqrt_pos.mpr (by exact_mod_cast hr)

/-! ## Schatten norms of a truncated-Fock spectrum -/

/-- Trace norm (Schatten 1-norm) of a Hermitian matrix, read off from its eigenvalue
list `λ ↦ (λᵢ)`: `‖X‖₁ = ∑ᵢ |λᵢ|` (Section 2 of 1111.0853v1). -/
public noncomputable def eigTraceNorm {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  ∑ i, |lam i|

/-- Squared Frobenius norm (Schatten 2-norm) of a Hermitian matrix, read off from its
eigenvalue list: `‖X‖₂² = ∑ᵢ λᵢ²`. -/
public noncomputable def eigFrobSq {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  ∑ i, (lam i) ^ 2

/-- Frobenius norm (Schatten 2-norm) of a Hermitian matrix, `‖X‖₂ = √(∑ᵢ λᵢ²)`. -/
public noncomputable def eigFrobNorm {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  Real.sqrt (eigFrobSq lam)

/-- The trace norm is non-negative. -/
public theorem eigTraceNorm_nonneg {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    0 ≤ eigTraceNorm lam := by
  simp only [eigTraceNorm]
  exact Finset.sum_nonneg (fun i _ => abs_nonneg (lam i))

/-- The squared Frobenius norm is non-negative. -/
public theorem eigFrobSq_nonneg {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    0 ≤ eigFrobSq lam := by
  simp only [eigFrobSq]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (lam i))

/-- The Frobenius norm is non-negative. -/
public theorem eigFrobNorm_nonneg {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    0 ≤ eigFrobNorm lam := Real.sqrt_nonneg _

/-- Squaring the Frobenius norm recovers the squared norm, `(‖X‖₂)² = ‖X‖₂²`. -/
public theorem eigFrobNorm_sq {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    eigFrobNorm lam ^ 2 = eigFrobSq lam :=
  Real.sq_sqrt (eigFrobSq_nonneg lam)

/-- The sign function `sgn` of a Hermitian matrix, defined eigenvalue-wise as in
Section 2.2 of 1111.0853v1. -/
public noncomputable def eigSign {ι : Type*} (lam : ι → ℝ) : ι → ℝ :=
  fun i => if lam i < 0 then -1 else if lam i = 0 then 0 else 1

/-- `sgn X` times `X` is the absolute value: `sgn(λᵢ) λᵢ = |λᵢ|`, the eigenvalue-wise
form of `sgn ρ · ρ = |ρ|` used after Eq. (10) of 1111.0853v1. -/
public theorem eigSign_mul {ι : Type*} (lam : ι → ℝ) (i : ι) :
    eigSign lam i * lam i = |lam i| := by
  by_cases h1 : lam i < 0
  · simp [eigSign, h1, abs_of_neg h1]
  · by_cases h2 : lam i = 0
    · simp [eigSign, h2]
    · have hpos : 0 < lam i := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      simp [eigSign, h1, h2, abs_of_pos hpos]

/-- The sign function is bounded by one in absolute value, `|sgn(λᵢ)| ≤ 1`, so that
`‖sgn ρ‖₂ ≤ √r` for a rank-`r` state (Section 2.2 of 1111.0853v1). -/
public theorem abs_eigSign_le_one {ι : Type*} (lam : ι → ℝ) (i : ι) :
    |eigSign lam i| ≤ 1 := by
  by_cases h1 : lam i < 0
  · simp [eigSign, h1]
  · by_cases h2 : lam i = 0
    · simp [eigSign, h2]
    · simp [eigSign, h1, h2]

/-- Cauchy-Schwarz on a support `T`: `∑ᵢ∈T |fᵢ| ≤ √|T| · √(∑ᵢ∈T fᵢ²)`. -/
public theorem sum_abs_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} (T : Finset ι) (f : ι → ℝ) :
    T.sum (fun i => |f i|) ≤
      Real.sqrt (T.card : ℝ) * Real.sqrt (T.sum (fun i => (f i) ^ 2)) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq T (fun i => |f i|) (fun _ => (1 : ℝ))
  have hsq : (T.sum (fun i => |f i|)) ^ 2 ≤ (T.sum (fun i => (f i) ^ 2)) * (T.card : ℝ) := by
    simpa [sq_abs, Finset.sum_const, nsmul_eq_mul] using hCS
  have hnn : 0 ≤ T.sum (fun i => |f i|) := Finset.sum_nonneg (fun i _ => abs_nonneg (f i))
  calc T.sum (fun i => |f i|)
      = Real.sqrt ((T.sum (fun i => |f i|)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((T.sum (fun i => (f i) ^ 2)) * (T.card : ℝ)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (T.sum (fun i => (f i) ^ 2)) * Real.sqrt (T.card : ℝ) :=
          Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg (f i))) (T.card : ℝ)
    _ = Real.sqrt (T.card : ℝ) * Real.sqrt (T.sum (fun i => (f i) ^ 2)) := by ring

/-- Hilbert-Schmidt/Frobenius inequality: `‖X‖₁ ≤ √(dim) ‖X‖₂` for a Hermitian matrix
in dimension `dim`. -/
public theorem eigTraceNorm_le_sqrt_card_mul_eigFrobNorm {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) :
    eigTraceNorm lam ≤ Real.sqrt (Fintype.card ι : ℝ) * eigFrobNorm lam := by
  simpa [eigTraceNorm, eigFrobNorm, eigFrobSq, Finset.card_univ] using
    sum_abs_le_sqrt_card_mul_sqrt_sum_sq (Finset.univ : Finset ι) lam

/-- The rank-`r` cone inequality `‖X‖₁ ≤ √r ‖X‖₂` of compressed sensing: a Hermitian
matrix whose spectrum is carried by at most `r` modes obeys the bound with the rank,
not the dimension (used after Eq. (12) of 1111.0853v1). -/
public theorem eigTraceNorm_le_rankScale_mul_eigFrobNorm {ι : Type*} [Fintype ι]
    (T : Finset ι) (lam : ι → ℝ) (r : ℕ)
    (hT : ∀ i, i ∉ T → lam i = 0) (hr : T.card ≤ r) :
    eigTraceNorm lam ≤ rankScale r * eigFrobNorm lam := by
  have hsum : eigTraceNorm lam = T.sum (fun i => |lam i|) := by
    simp only [eigTraceNorm]
    exact (Finset.sum_subset (Finset.subset_univ T)
      (fun i _ hi => by simp [hT i hi])).symm
  have hsum2 : eigFrobSq lam = T.sum (fun i => (lam i) ^ 2) := by
    simp only [eigFrobSq]
    exact (Finset.sum_subset (Finset.subset_univ T)
      (fun i _ hi => by simp [hT i hi])).symm
  have hcard : Real.sqrt (T.card : ℝ) ≤ rankScale r := by
    simp only [rankScale]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
  calc eigTraceNorm lam = T.sum (fun i => |lam i|) := hsum
    _ ≤ Real.sqrt (T.card : ℝ) * Real.sqrt (T.sum (fun i => (lam i) ^ 2)) :=
          sum_abs_le_sqrt_card_mul_sqrt_sum_sq T lam
    _ = Real.sqrt (T.card : ℝ) * eigFrobNorm lam := by rw [← hsum2]; rfl
    _ ≤ rankScale r * eigFrobNorm lam :=
          mul_le_mul_of_nonneg_right hcard (eigFrobNorm_nonneg lam)

/-! ## Hilbert-Schmidt geometry and the sampling operator (1) -/

/-- Hilbert-Schmidt inner product `(A,B) = Tr(AᵀB)` on real `n × n` matrices, the real
counterpart of the scalar product `(A,B) = Tr(A†B)` of Eq. (1) of 1111.0853v1. -/
public noncomputable def hsInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- Squared Frobenius norm `‖A‖₂² = (A,A)`. -/
public noncomputable def frobSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := hsInner A A

/-- Frobenius norm `‖A‖₂ = √(A,A)`, the Schatten 2-norm of Section 2 of 1111.0853v1. -/
public noncomputable def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobSq A)

/-- The Hilbert-Schmidt product is symmetric. -/
public theorem hsInner_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    hsInner A B = hsInner B A := by
  simp only [hsInner]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))

/-- The squared Frobenius norm is non-negative. -/
public theorem frobSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobSq A := by
  simp only [frobSq, hsInner]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (A i j)))

/-- The Frobenius norm is non-negative. -/
public theorem frobNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- Squaring the Frobenius norm recovers the squared norm, `(‖A‖₂)² = ‖A‖₂²`. -/
public theorem frobNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm A ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

/-- Additivity of the Hilbert-Schmidt product in its second argument. -/
public theorem hsInner_add_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    hsInner A (B + C) = hsInner A B + hsInner A C := by
  simp only [hsInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Homogeneity of the Hilbert-Schmidt product in its second argument. -/
public theorem hsInner_smul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp only [hsInner, Matrix.smul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- The prefactor `n²/m` of the sampling operator (1). -/
public noncomputable def sampleCoeff (n m : ℕ) : ℝ := (n : ℝ) ^ 2 / (m : ℝ)

/-- The sampling operator `R : σ ↦ (n²/m) ∑ᵢ (wᵢ,σ) wᵢ` of Eq. (1) of 1111.0853v1,
for the `m` measured observables indexed by a finite type with `card ι = m`. -/
public noncomputable def sampling {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → Matrix (Fin n) (Fin n) ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sampleCoeff n (Fintype.card ι) • ∑ α, hsInner (w α) σ • w α

/-- Linearity of the sampling operator (1) in its argument. -/
public theorem sampling_add {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → Matrix (Fin n) (Fin n) ℝ) (σ τ : Matrix (Fin n) (Fin n) ℝ) :
    sampling w (σ + τ) = sampling w σ + sampling w τ := by
  simp only [sampling, hsInner_add_right, add_smul, Finset.sum_add_distrib, smul_add]

/-- Homogeneity of the sampling operator (1) in its argument. -/
public theorem sampling_smul {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) :
    sampling w (c • σ) = c • sampling w σ := by
  simp only [sampling, hsInner_smul_right, mul_smul]
  rw [← Finset.smul_sum, smul_smul, smul_smul, mul_comm]

/-- Feasibility for the trace-minimization program (2) of 1111.0853v1: `σ` reproduces
the measured data of `ρ`, i.e. `R σ = R ρ`. -/
public def IsFeasible {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → Matrix (Fin n) (Fin n) ℝ) (rho sigma : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  sampling w sigma = sampling w rho

/-- The program (2) of 1111.0853v1: `σ` minimizes `‖σ‖₁` over the feasible set of `ρ`,
the trace norm being supplied as the function `tn`. -/
public def IsTraceMinimiser {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → Matrix (Fin n) (Fin n) ℝ) (tn : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (rho sigma : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFeasible w rho sigma ∧ ∀ tau, IsFeasible w rho tau → tn sigma ≤ tn tau

/-! ## Tight frames (3) and generalized tight frames (4) -/

/-- Definition 1 of 1111.0853v1 (Eq. (3)): a finite family of observables whose
projectors `σ ↦ (w_α,σ) w_α` average to `n⁻²` times the identity,
`(1/|S|) ∑_α P_α = 1/n²`. The probability measure `µ` of the paper is modelled by the
uniform average over the finite index set. -/
public def IsTightFrame {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    (Fintype.card ι : ℝ)⁻¹ • (∑ α, hsInner (w α) σ • w α) = ((n : ℝ) ^ 2)⁻¹ • σ

/-- Definition 2 of 1111.0853v1 (Eq. (4)): a generalized tight frame, whose positive
operators `Q_α` average to `n⁻²` times the identity, `(1/|S|) ∑_α Q_α = 1/n²`. -/
public def IsGeneralizedTightFrame {ι : Type*} [Fintype ι] {n : ℕ}
    (Q : ι → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (Fintype.card ι : ℝ)⁻¹ • (∑ α, Q α) =
    ((n : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Eq. (3) implies exact reconstruction from a full tight frame: with all `m = |S|`
settings of a tight frame, the sampling operator (1) reproduces the state, `R σ = σ`. -/
public theorem sampling_tightFrame {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 0 < n) (hι : 0 < Fintype.card ι)
    (w : ι → Matrix (Fin n) (Fin n) ℝ) (h : IsTightFrame w)
    (σ : Matrix (Fin n) (Fin n) ℝ) : sampling w σ = σ := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcne : (Fintype.card ι : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hι
    exact hpos.ne'
  have hS : (∑ α, hsInner (w α) σ • w α)
      = (Fintype.card ι : ℝ) • (((n : ℝ) ^ 2)⁻¹ • σ) := by
    calc (∑ α, hsInner (w α) σ • w α)
        = (Fintype.card ι : ℝ) •
            ((Fintype.card ι : ℝ)⁻¹ • (∑ α, hsInner (w α) σ • w α)) :=
            (smul_inv_smul₀ hcne _).symm
      _ = (Fintype.card ι : ℝ) • (((n : ℝ) ^ 2)⁻¹ • σ) := by rw [h σ]
  rw [sampling, hS, smul_smul, smul_smul]
  have hcoef : sampleCoeff n (Fintype.card ι) * (Fintype.card ι : ℝ) * ((n : ℝ) ^ 2)⁻¹ = 1 := by
    simp only [sampleCoeff]
    field_simp
  rw [hcoef, one_smul]

/-! ## Theorem 1: the certificate constants and condition (5) -/

/-- The certificate constants of Theorem 1 of 1111.0853v1: `c₁ = ‖P_T Y − sgn ρ‖₂`,
`c₂ = ‖P_{T^⊥} Y‖` and `c₃ = ‖P_T R P_T − P_T‖`. -/
public structure Cert where
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ

/-- The threshold `K = (1/n) √((1 − c₃)/m)` of Eqs. (5) and (9) of 1111.0853v1. -/
public noncomputable def thm1Threshold (n m : ℝ) (c : Cert) : ℝ :=
  (1 / n) * Real.sqrt ((1 - c.c3) / m)

/-- Hypothesis (5) of Theorem 1 of 1111.0853v1:
`(1/n) √((1 − c₃)/m) (1 − c₂) − c₁ > 0`. -/
public noncomputable def thm1Condition (n m : ℝ) (c : Cert) : Prop :=
  0 < thm1Threshold n m c * (1 - c.c2) - c.c1

/-- Condition (5) unfolded: it says exactly `c₁ < K (1 − c₂)` with `K` the threshold
`(1/n) √((1 − c₃)/m)`. -/
public theorem thm1Condition_c1_lt (n m : ℝ) (c : Cert) (h : thm1Condition n m c) :
    c.c1 < thm1Threshold n m c * (1 - c.c2) := by
  simp only [thm1Condition] at h
  linarith

/-- The comparison behind (12) of 1111.0853v1: if `K‖Δ_T‖₂ ≤ ‖Δ_T^⊥‖₂` (the complement
of (9)) and `c₁ < K(1 − c₂)`, then `c₁‖Δ_T‖₂ < (1 − c₂)‖Δ_T^⊥‖₂`, so the pairing
estimate (12) is strictly positive. -/
public theorem thm1_pair_gap {K c1 c2 x y : ℝ}
    (hx : 0 < x) (hc2 : c2 ≤ 1) (h5 : c1 < K * (1 - c2)) (h9 : K * x ≤ y) :
    c1 * x < (1 - c2) * y := by
  have hd : 0 ≤ 1 - c2 := by linarith
  have h1 : c1 * x < (K * (1 - c2)) * x := mul_lt_mul_of_pos_right h5 hx
  have h2 : (K * (1 - c2)) * x = (1 - c2) * (K * x) := by ring
  have h3 : (1 - c2) * (K * x) ≤ (1 - c2) * y := mul_le_mul_of_nonneg_left h9 hd
  linarith

/-- Theorem 1, trace-norm half of the proof, Eqs. (10)-(12) of 1111.0853v1: the
pinching bound `‖ρ+Δ‖₁ ≥ ‖ρ‖₁ + (sgn ρ + sgn Δ_T^⊥, Δ)` combined with the pairing
estimate `(sgn ρ + sgn Δ_T^⊥, Δ) ≥ (1 − c₂)‖Δ_T^⊥‖₂ − c₁‖Δ_T‖₂` makes every deviation
strictly trace-norm increasing. -/
public theorem thm1_trace_norm_increase {K c1 c2 x y rhoNorm pairTerm pertNorm : ℝ}
    (hx : 0 < x) (hc2 : c2 ≤ 1) (h5 : c1 < K * (1 - c2)) (h9 : K * x ≤ y)
    (hpinch : rhoNorm + pairTerm ≤ pertNorm)
    (hpair : (1 - c2) * y - c1 * x ≤ pairTerm) :
    rhoNorm < pertNorm := by
  have hgap := thm1_pair_gap hx hc2 h5 h9
  linarith

/-- Theorem 1 of 1111.0853v1 assembled: under condition (5), in the case
`K‖Δ_T‖₂ ≤ ‖Δ_T^⊥‖₂` complementary to (9), the deviation strictly increases the trace
norm. -/
public theorem thm1_of_condition {n m : ℝ} (c : Cert) {x y rhoNorm pairTerm pertNorm : ℝ}
    (hx : 0 < x) (hc2 : c.c2 ≤ 1) (h5 : thm1Condition n m c)
    (h9 : thm1Threshold n m c * x ≤ y)
    (hpinch : rhoNorm + pairTerm ≤ pertNorm)
    (hpair : (1 - c.c2) * y - c.c1 * x ≤ pairTerm) :
    rhoNorm < pertNorm :=
  thm1_trace_norm_increase hx hc2 (thm1Condition_c1_lt n m c h5) h9 hpinch hpair

/-- Eqs. (6)-(9) of 1111.0853v1: the lower bound (7) on `‖RΔ_T‖₂²`, the upper bound
`‖RΔ_T^⊥‖₂² ≤ n⁴‖Δ_T^⊥‖₂²` and the domination (9) give (6), so a feasible deviation
`R Δ = 0` is impossible; this is the infeasibility alternative of Theorem 1. -/
public theorem thm1_infeasible {n m c3 x y a b : ℝ} (P : Prop)
    (hn : 0 < n) (hm : 0 < m) (hc3 : c3 < 1) (hx : 0 < x) (hy : 0 ≤ y)
    (ha : (n ^ 2 / m) * (1 - c3) * x ^ 2 ≤ a)
    (hb : b ≤ n ^ 4 * y ^ 2)
    (h9 : y < (1 / n) * Real.sqrt ((1 - c3) / m) * x)
    (hP : P → a = b) : ¬ P := by
  have hnu : (0 : ℝ) < (1 - c3) / m := by
    apply div_pos (by linarith)
    exact_mod_cast hm
  have hyx : y ^ 2 < ((1 / n) * Real.sqrt ((1 - c3) / m) * x) ^ 2 := by
    have h := mul_self_lt_mul_self hy h9
    nlinarith [h]
  have hK2 : ((1 / n) * Real.sqrt ((1 - c3) / m)) ^ 2 = (1 - c3) / (n ^ 2 * m) := by
    have hs : (Real.sqrt ((1 - c3) / m)) ^ 2 = (1 - c3) / m := Real.sq_sqrt (le_of_lt hnu)
    rw [mul_pow, hs]
    field_simp
  have hy2 : y ^ 2 < ((1 - c3) / (n ^ 2 * m)) * x ^ 2 := by
    calc y ^ 2 < ((1 / n) * Real.sqrt ((1 - c3) / m) * x) ^ 2 := hyx
      _ = ((1 / n) * Real.sqrt ((1 - c3) / m)) ^ 2 * x ^ 2 := by ring
      _ = ((1 - c3) / (n ^ 2 * m)) * x ^ 2 := by rw [hK2]
  have hn4 : (0 : ℝ) < n ^ 4 := by positivity
  have hscale : n ^ 4 * (((1 - c3) / (n ^ 2 * m)) * x ^ 2) = (n ^ 2 / m) * (1 - c3) * x ^ 2 := by
    field_simp
  have hba : b < a := by
    have hs1 : n ^ 4 * y ^ 2 < n ^ 4 * (((1 - c3) / (n ^ 2 * m)) * x ^ 2) :=
      mul_lt_mul_of_pos_left hy2 hn4
    rw [hscale] at hs1
    linarith
  intro hP'
  have hab : a = b := hP hP'
  linarith

/-- Theorem 1 of 1111.0853v1 (uniqueness of the solution of (2)): if every non-zero
feasible deviation strictly increases the trace norm — which is what condition (5)
establishes through (6)-(12) — then `ρ` is the unique minimiser of the
trace-minimization program (2). -/
public theorem thm1_unique_minimiser {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → Matrix (Fin n) (Fin n) ℝ) (rho : Matrix (Fin n) (Fin n) ℝ)
    (tn : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hstrict : ∀ D, sampling w D = 0 → D ≠ 0 → tn rho < tn (rho + D)) :
    ∀ sigma, IsFeasible w rho sigma → sigma ≠ rho → tn rho < tn sigma := by
  intro sigma hsig hne
  have hD : sampling w (sigma - rho) = 0 := by
    have hdecomp : sigma - rho = sigma + (-1 : ℝ) • rho := by
      rw [neg_one_smul, sub_eq_add_neg]
    rw [hdecomp, sampling_add, sampling_smul, hsig]
    simp
  have hDne : sigma - rho ≠ 0 := sub_ne_zero.mpr hne
  have hlt : tn rho < tn (rho + (sigma - rho)) := hstrict (sigma - rho) hD hDne
  rwa [show rho + (sigma - rho) = sigma from by rw [add_comm, sub_add_cancel]] at hlt

/-! ## Large deviation bounds (14) and (15) -/

/-- The operator-Bernstein tail bound of Lemma 2 (Eq. (15)) of 1111.0853v1:
`P[‖S‖ > t] ≤ 2n exp(−t²/(4V))`. -/
public noncomputable def bernsteinTail (n V t : ℝ) : ℝ :=
  2 * n * Real.exp (-(t ^ 2) / (4 * V))

/-- The large-deviation bound for the projected sampling operator of Lemma 1
(Eq. (14)) of 1111.0853v1: `P[‖P_T R P_T − P_T‖ > t] ≤ 4 n r exp(−t²κ/(8ν))`. -/
public noncomputable def samplingTail (n r kap nu t : ℝ) : ℝ :=
  4 * n * r * Real.exp (-(t ^ 2 * kap) / (8 * nu))

/-- Lemma 1 from Lemma 2: inserting the variance bound (17), `V = mV₀² = 2nνr/m`, and
the oversampling factor `κ = m/(nr)` into the exponent of (15) reproduces the exponent
of (14), as asserted after Eq. (18) of 1111.0853v1. -/
public theorem deviation_exponent_eq {t kap nu n r m : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (hnu : 0 < nu)
    (hkap : kap = m / (n * r)) :
    -(t ^ 2 * kap) / (8 * nu) = -(t ^ 2) / (4 * (2 * n * nu * r / m)) := by
  subst hkap
  field_simp
  ring

/-- The admissibility range `t ≤ 2V/c` of Lemma 2 becomes `t ≤ 2` for the projected
sampling operator, which is precisely the hypothesis `t < 2` of Lemma 1 of
1111.0853v1. -/
public theorem bernstein_range_eq {kap nu n r m : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hm : 0 < m) (hnu : 0 < nu)
    (hkap : kap = m / (n * r)) :
    2 * (2 * n * nu * r / m) / (2 * nu / kap) = 2 := by
  subst hkap
  field_simp

/-- The Fourier-type threshold of Eq. (13) of 1111.0853v1:
`µ(C) ≤ 1/(16 √(r n² m))`. -/
public noncomputable def fourierThreshold (n r m : ℝ) : ℝ :=
  1 / (16 * Real.sqrt (r * n ^ 2 * m))

/-- The threshold (13) is positive for positive dimension data. -/
public theorem fourierThreshold_pos {n r m : ℝ} (hn : 0 < n) (hr : 0 < r) (hm : 0 < m) :
    0 < fourierThreshold n r m := by
  have hprod : (0 : ℝ) < r * n ^ 2 * m := by positivity
  have hden : (0 : ℝ) < 16 * Real.sqrt (r * n ^ 2 * m) := by positivity
  simp only [fourierThreshold]
  exact div_pos one_pos hden

/-- Eq. (13) in cleared form: `µ(C) ≤ 1/(16 √(r n² m))` is equivalent to
`16 √(r n² m) µ(C) ≤ 1`, the form in which the Fourier-type hypothesis of Theorem 2 of
1111.0853v1 is used. -/
public theorem fourierThreshold_le_iff {mu n r m : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hm : 0 < m) :
    mu ≤ fourierThreshold n r m ↔ mu * (16 * Real.sqrt (r * n ^ 2 * m)) ≤ 1 := by
  have hprod : (0 : ℝ) < r * n ^ 2 * m := by positivity
  have hden : (0 : ℝ) < 16 * Real.sqrt (r * n ^ 2 * m) := by positivity
  simp only [fourierThreshold]
  rw [le_div_iff₀ hden]

/-! ## RIP-based Frobenius and trace-norm error bounds -/

/-- Restricted-isometry (RIP) Frobenius error bound: from `‖Δ‖₂ ≤ α‖Δ_T^⊥‖₁/√r + βε`,
the cone condition `‖Δ_T^⊥‖₁ ≤ ‖Δ_T‖₁ + 2‖ρ_T^⊥‖₁` and `‖Δ_T‖₁ ≤ √r‖Δ‖₂` with
`α < 1`, the Frobenius error obeys
`‖Δ‖₂ ≤ (2α‖ρ_T^⊥‖₁ + βε√r)/((1 − α)√r)` (the robust-recovery bound of Section 4 of
1111.0853v1). -/
public theorem rip_frob_bound {al be eps rtperp nT nPerp u s : ℝ}
    (hal0 : 0 ≤ al) (hal1 : al < 1) (_hs : 0 < s)
    (h1 : u ≤ al * nPerp + be * eps * s)
    (h2 : nPerp ≤ nT + 2 * rtperp)
    (h3 : nT ≤ u) :
    u ≤ (2 * al * rtperp + be * eps * s) / (1 - al) := by
  have hp : nPerp ≤ u + 2 * rtperp := by linarith
  have halp : al * nPerp ≤ al * (u + 2 * rtperp) := mul_le_mul_of_nonneg_left hp hal0
  have hkey : (1 - al) * u ≤ 2 * al * rtperp + be * eps * s := by
    nlinarith [h1, halp]
  have hden : 0 < 1 - al := by linarith
  rw [le_div_iff₀ hden]
  linarith

/-- The RIP Frobenius bound with `s = √r`, the rank scale of the low-rank hypothesis. -/
public theorem rip_frob_bound_nat {al be eps rtperp nT nPerp u : ℝ} {r : ℕ}
    (hal0 : 0 ≤ al) (hal1 : al < 1) (hr : 0 < r)
    (h1 : u ≤ al * nPerp + be * eps * rankScale r)
    (h2 : nPerp ≤ nT + 2 * rtperp)
    (h3 : nT ≤ u) :
    u ≤ (2 * al * rtperp + be * eps * rankScale r) / (1 - al) :=
  rip_frob_bound hal0 hal1 (rankScale_pos hr) h1 h2 h3

/-- Trace-norm error bound: `‖Δ‖₁ ≤ ‖Δ_T‖₁ + ‖Δ_T^⊥‖₁` together with the cone
condition `‖Δ_T^⊥‖₁ ≤ ‖Δ_T‖₁ + 2‖ρ_T^⊥‖₁` and the rank-`r` inequality
`‖Δ_T‖₁ ≤ √r ‖Δ‖₂` gives `‖Δ‖₁ ≤ 2√r ‖Δ‖₂ + 2‖ρ_T^⊥‖₁`. -/
public theorem rip_trace_bound {nTot1 nT1 nP1 nTot rtperp s : ℝ}
    (h1 : nTot1 ≤ nT1 + nP1) (h2 : nP1 ≤ nT1 + 2 * rtperp) (h3 : nT1 ≤ s * nTot) :
    nTot1 ≤ 2 * s * nTot + 2 * rtperp := by
  linarith

/-- The trace-norm error bound with the rank scale `√r`. -/
public theorem rip_trace_bound_nat {nTot1 nT1 nP1 nTot rtperp : ℝ} {r : ℕ}
    (h1 : nTot1 ≤ nT1 + nP1) (h2 : nP1 ≤ nT1 + 2 * rtperp)
    (h3 : nT1 ≤ rankScale r * nTot) :
    nTot1 ≤ 2 * rankScale r * nTot + 2 * rtperp :=
  rip_trace_bound h1 h2 h3

/-- Eq. (19) of 1111.0853v1: the golfing scheme contracts the `T`-part error by a
factor `1/2` per step, so after `l` steps `e_l · 2^l ≤ e₀`. -/
public theorem golfing_contraction (e : ℕ → ℝ) (l : ℕ)
    (hstep : ∀ i, i < l → e (i + 1) ≤ e i / 2) :
    e l * 2 ^ l ≤ e 0 := by
  induction l with
  | zero => simp
  | succ k ih =>
      have h1 : e (k + 1) * 2 ≤ e k := by
        have hstepk := hstep k (Nat.lt_succ_self k)
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)] at hstepk
        linarith
      have h2 : e k * 2 ^ k ≤ e 0 :=
        ih (fun i hi => hstep i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      have h3 : (0 : ℝ) ≤ 2 ^ k := by positivity
      have h4 : e (k + 1) * 2 ^ (k + 1) = (e (k + 1) * 2) * 2 ^ k := by
        rw [pow_succ]
        ring
      rw [h4]
      have h5 : (e (k + 1) * 2) * 2 ^ k ≤ e k * 2 ^ k :=
        mul_le_mul_of_nonneg_right h1 h3
      linarith

/-! ## Fidelity truncation inequalities -/

/-- Weight of the first `n` Fock modes of a unit vector `ψ`,
`∑_{i<n} |ψᵢ|²`, i.e. the squared fidelity `⟨ψ|P_n|ψ⟩` with the truncated state. -/
public noncomputable def truncWeight {N : ℕ} (psi : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin N, if (i : ℕ) < n then (psi i) ^ 2 else 0

/-- Weight of the discarded tail `∑_{i≥n} |ψᵢ|²` beyond the cut-off at `n` modes. -/
public noncomputable def tailWeight {N : ℕ} (psi : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin N, if (i : ℕ) < n then 0 else (psi i) ^ 2

/-- The truncated weight and the discarded tail add up to the norm of `ψ`. -/
public theorem truncWeight_add_tailWeight {N : ℕ} (psi : Fin N → ℝ) (n : ℕ) :
    truncWeight psi n + tailWeight psi n = ∑ i, (psi i) ^ 2 := by
  simp only [truncWeight, tailWeight]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : (i : ℕ) < n
  · simp [h]
  · simp [h]

/-- Fidelity truncation inequality (Section 5 of 1111.0853v1): for a normalized state
vector `ψ` in the truncated Fock space of dimension `N`, the squared fidelity `1 − tail`
of the state with its cut-off at `n` modes is exactly one minus the discarded tail
weight. -/
public theorem fidelity_truncation {N : ℕ} (psi : Fin N → ℝ)
    (h : ∑ i, (psi i) ^ 2 = 1) (n : ℕ) :
    truncWeight psi n = 1 - tailWeight psi n := by
  have hsplit := truncWeight_add_tailWeight psi n
  linarith

/-- The truncated fidelity never exceeds one, `⟨ψ|P_n|ψ⟩ ≤ 1`. -/
public theorem truncWeight_le_one {N : ℕ} (psi : Fin N → ℝ)
    (h : ∑ i, (psi i) ^ 2 = 1) (n : ℕ) :
    truncWeight psi n ≤ 1 := by
  have h1 : truncWeight psi n = 1 - tailWeight psi n := fidelity_truncation psi h n
  have h2 : 0 ≤ tailWeight psi n := by
    simp only [tailWeight]
    refine Finset.sum_nonneg (fun i _ => ?_)
    by_cases hi : (i : ℕ) < n
    · simp [hi]
    · simpa [hi] using sq_nonneg (psi i)
  linarith

/-- The discarded tail weight is non-negative. -/
public theorem tailWeight_nonneg {N : ℕ} (psi : Fin N → ℝ) (n : ℕ) :
    0 ≤ tailWeight psi n := by
  simp only [tailWeight]
  refine Finset.sum_nonneg (fun i _ => ?_)
  by_cases hi : (i : ℕ) < n
  · simp [hi]
  · simpa [hi] using sq_nonneg (psi i)

/-- Truncation at a cut-off beyond the truncation dimension is exact: if `n ≥ N` the
tail weight vanishes and the fidelity is one. -/
public theorem tailWeight_eq_zero {N n : ℕ} (hn : N ≤ n) (psi : Fin N → ℝ) :
    tailWeight psi n = 0 := by
  simp only [tailWeight]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hi : (i : ℕ) < n := lt_of_lt_of_le i.isLt hn
  simp [hi]

end QatlibQuantumMeasurement.Papers.CVCompSens11

end
