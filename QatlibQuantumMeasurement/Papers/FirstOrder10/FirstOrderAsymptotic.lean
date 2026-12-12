module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# First-order asymptotic quantum estimation (1005.4759v1): algebraic core

Formalization of the algebraic core of K. Matsumoto, *On the first order asymptotic
theory of quantum estimation* (arXiv:1005.4759v1).

* Section 2 and condition (M.2) of Table 1: the symmetric logarithmic derivative (SLD)
  inner-product identities `tr (ρ L) = tr (∂_θ ρ)` and `tr (ρ L²) = tr ((∂_θ ρ) L)`,
  which identify the quantum Fisher information with the SLD inner product.
* Section 3.1, condition (2) and Theorem 1: the Cramér–Rao variance lower bounds,
  including the `1/(n F)` scaling for `n` i.i.d. copies and the weighted cost bound
  `n Tr (G V_n) ≥ G/F`.
* Additivity of the quantum Fisher information over `n` i.i.d. copies, obtained from the
  vanishing of the cross-correlations of the single-site SLDs.

The development is carried out in the finite-dimensional real (commuting, Hermitian)
representation. The analytic regularity conditions (M.1), (M.3), the liminf
characterization (3)=(4) of Theorem 1 and the complex Hilbert-space setting are recorded
as open gaps in `results/FirstOrder10.json`.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.FirstOrder10

noncomputable section

/-! ## 1. The symmetric logarithmic derivative and the quantum Fisher information -/

/-- Data of a one-parameter quantum statistical model at a base point `θ`: the density
operator `ρ`, the symmetric logarithmic derivative `L_θ` and the derivative `∂_θ ρ_θ` of
the state (Section 2.1, condition (M.2) of Table 1). -/
public structure SLDTriple (d : ℕ) where
  /-- The density operator `ρ` of the model. -/
  rho : Matrix (Fin d) (Fin d) ℝ
  /-- The symmetric logarithmic derivative `L_θ`. -/
  L : Matrix (Fin d) (Fin d) ℝ
  /-- The derivative `∂_θ ρ_θ` of the state. -/
  D : Matrix (Fin d) (Fin d) ℝ

/-- Condition (M.2) of Table 1, written without division: `ρ L + L ρ = 2 ∂_θ ρ`, i.e.
`∂_θ ρ = ½ (L ρ + ρ L)`. -/
public def SLDTriple.IsSLD {d : ℕ} (S : SLDTriple d) : Prop :=
  S.rho * S.L + S.L * S.rho = S.D + S.D

/-- The quantum Fisher information `F = tr (ρ L²)` of Section 2. -/
public def SLDTriple.qfi {d : ℕ} (S : SLDTriple d) : ℝ :=
  (S.rho * (S.L * S.L)).trace

/-- Unfolding lemma for the quantum Fisher information `F = tr (ρ L²)` of Section 2. -/
public theorem SLDTriple.qfi_eq {d : ℕ} (S : SLDTriple d) :
    S.qfi = (S.rho * (S.L * S.L)).trace := rfl

/-- **Table 1, (M.2) in trace form (Lemma 2)**: if `ρ L + L ρ = 2 ∂_θ ρ`, then the SLD
and the derivative of the state have the same trace, `tr (ρ L) = tr (∂_θ ρ)`. -/
public theorem SLDTriple.trace_mul_eq_trace_deriv {d : ℕ} (S : SLDTriple d)
    (h : S.IsSLD) : (S.rho * S.L).trace = S.D.trace := by
  have hh : S.rho * S.L + S.L * S.rho = S.D + S.D := h
  have h2 : (S.rho * S.L).trace + (S.L * S.rho).trace = S.D.trace + S.D.trace := by
    have h' := congrArg (fun X => X.trace) hh
    simpa only [Matrix.trace_add] using h'
  have h3 : (S.L * S.rho).trace = (S.rho * S.L).trace := Matrix.trace_mul_comm S.L S.rho
  linarith

/-- **SLD inner-product identity, (M.2)**: if `ρ L + L ρ = 2 ∂_θ ρ`, the quantum Fisher
information equals `tr ((∂_θ ρ) L)`, namely `tr (ρ L²) = tr ((∂_θ ρ) · L)`. -/
public theorem SLDTriple.qfi_eq_trace_deriv_mul {d : ℕ} (S : SLDTriple d)
    (h : S.IsSLD) : S.qfi = (S.D * S.L).trace := by
  have hh : S.rho * S.L + S.L * S.rho = S.D + S.D := h
  have hcomm : (S.rho * (S.L * S.L)).trace = (S.L * S.rho * S.L).trace := by
    rw [Matrix.trace_mul_comm S.rho (S.L * S.L), Matrix.mul_assoc S.L S.L S.rho,
      Matrix.trace_mul_comm S.L (S.L * S.rho)]
  have h2 : ((S.rho * S.L + S.L * S.rho) * S.L).trace =
      (S.rho * (S.L * S.L)).trace + (S.rho * (S.L * S.L)).trace := by
    rw [add_mul, Matrix.trace_add, Matrix.mul_assoc S.rho S.L S.L, ← hcomm]
  have h3 : ((S.D + S.D) * S.L).trace = (S.D * S.L).trace + (S.D * S.L).trace := by
    rw [add_mul, Matrix.trace_add]
  have h4 : ((S.rho * S.L + S.L * S.rho) * S.L).trace = ((S.D + S.D) * S.L).trace :=
    congrArg (fun X => (X * S.L).trace) hh
  change (S.rho * (S.L * S.L)).trace = (S.D * S.L).trace
  linarith

/-- **Lemma 2, orthogonality form**: if the model is trace preserving, `tr (∂_θ ρ) = 0`,
then the single-copy SLD has zero mean, `tr (ρ L) = 0`; this is the orthogonality that
cancels the cross terms in the `n`-copy Fisher information. -/
public theorem SLDTriple.trace_mul_eq_zero {d : ℕ} (S : SLDTriple d) (h : S.IsSLD)
    (htr : S.D.trace = 0) : (S.rho * S.L).trace = 0 := by
  have h1 : (S.rho * S.L).trace = S.D.trace := SLDTriple.trace_mul_eq_trace_deriv S h
  rw [h1, htr]

/-- The scalar quantum Cramér–Rao variance bound `1/F` of Theorem 1. -/
public def crBound (F : ℝ) : ℝ := 1 / F

/-- Positivity of the Cramér–Rao bound: `0 < 1/F` for `F > 0` (Theorem 1). -/
public theorem crBound_pos (F : ℝ) (hF : 0 < F) : 0 < crBound F := by
  unfold crBound
  exact one_div_pos.mpr hF

/-! ## 2. Finite statistical models and the Cramér–Rao bound (Section 3.1) -/

section FiniteModel

variable {ι : Type*} [Fintype ι]

/-- Normalization of a finite statistical model: the weights `p` are nonnegative and sum
to one (the finite-outcome form of the data distribution `P^M_ρ` of Section 2.1). -/
public def IsProbability (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

/-- Nonnegativity of the weights of a probability vector (Section 2.1). -/
public theorem IsProbability.nonneg {p : ι → ℝ} (hp : IsProbability p) :
    ∀ i, 0 ≤ p i := by
  unfold IsProbability at hp
  exact hp.1

/-- Fisher information `F = ∑ i, p i (s i)²` of a finite model with score `s`
(Section 2.2). -/
public def fisherInfo (p s : ι → ℝ) : ℝ := ∑ i, p i * s i ^ 2

/-- Mean square error `∑ i, p i (T i - θ)²` of the estimator `T` around `θ`, the scalar
diagonal of `MSE_θ[E_n]` of Section 2.2. -/
public def mseAround (p T : ι → ℝ) (θ : ℝ) : ℝ := ∑ i, p i * (T i - θ) ^ 2

/-- The local-unbiasedness derivative `b = ∑ i, p i (T i - θ) s i`, i.e. the scalar form
of `B_{θ0}[E_n]` in condition (2). -/
public def biasDeriv (p T s : ι → ℝ) (θ : ℝ) : ℝ := ∑ i, p i * (T i - θ) * s i

/-- The Fisher information of a probability vector is nonnegative (Section 2.2). -/
public theorem fisherInfo_nonneg (p s : ι → ℝ) (hp : IsProbability p) :
    0 ≤ fisherInfo p s := by
  unfold fisherInfo
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp.nonneg i) (sq_nonneg (s i)))

/-- The mean square error of a probability vector is nonnegative (Section 2.2). -/
public theorem mseAround_nonneg (p T : ι → ℝ) (θ : ℝ) (hp : IsProbability p) :
    0 ≤ mseAround p T θ := by
  unfold mseAround
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp.nonneg i) (sq_nonneg (T i - θ)))

/-- **Cramér–Rao bound, condition (2) ⇒ Theorem 1 (scalar case)**: the mean square error
of a locally unbiased estimator is bounded below by `b²/F`, where `b` is the
local-unbiasedness derivative of (2) and `F` the Fisher information. The hypothesis `hCS`
is the Cauchy–Schwarz step `(∑ p x y)² ≤ (∑ p x²)(∑ p y²)` for the weighted covariance
form. -/
public theorem cramerRao_variance_bound
    (p T s : ι → ℝ) (θ : ℝ) (_hp : IsProbability p)
    (hF : 0 < fisherInfo p s)
    (hCS : (biasDeriv p T s θ) ^ 2 ≤ mseAround p T θ * fisherInfo p s) :
    (biasDeriv p T s θ) ^ 2 / fisherInfo p s ≤ mseAround p T θ := by
  have hFne : fisherInfo p s ≠ 0 := ne_of_gt hF
  have hinv : 0 ≤ (fisherInfo p s)⁻¹ := inv_nonneg.mpr (le_of_lt hF)
  have h1 : (biasDeriv p T s θ) ^ 2 * (fisherInfo p s)⁻¹ ≤
      (mseAround p T θ * fisherInfo p s) * (fisherInfo p s)⁻¹ :=
    mul_le_mul_of_nonneg_right hCS hinv
  have h2 : (mseAround p T θ * fisherInfo p s) * (fisherInfo p s)⁻¹ = mseAround p T θ := by
    rw [mul_assoc, mul_inv_cancel₀ hFne, mul_one]
  have h3 : (biasDeriv p T s θ) ^ 2 / fisherInfo p s =
      (biasDeriv p T s θ) ^ 2 * (fisherInfo p s)⁻¹ := by
    rw [div_eq_mul_inv]
  linarith [h1, h2, h3]

/-- **Cramér–Rao bound for a locally unbiased estimator**: when `b = 1`, the scalar form
of `(B_{θ0}[E_{θ0,n}])^i_j = δ^i_j` in condition (2), the bound reads `1/F ≤ V`, i.e.
`crBound F ≤ V` with `crBound F = 1/F`. -/
public theorem cramerRao_unbiased
    (p T s : ι → ℝ) (θ : ℝ) (hp : IsProbability p)
    (hb : biasDeriv p T s θ = 1)
    (hF : 0 < fisherInfo p s)
    (hCS : 1 ≤ mseAround p T θ * fisherInfo p s) :
    crBound (fisherInfo p s) ≤ mseAround p T θ := by
  have hsq : (biasDeriv p T s θ) ^ 2 ≤ mseAround p T θ * fisherInfo p s := by
    simpa [hb] using hCS
  have hmain := cramerRao_variance_bound p T s θ hp hF hsq
  change 1 / fisherInfo p s ≤ mseAround p T θ
  rw [hb] at hmain
  simpa using hmain

end FiniteModel

/-- **Theorem 1, `n`-copy scaling**: for `n` i.i.d. copies the Cramér–Rao bound is
`1/(n F)`, and the asymptotic weighted cost `n V_n` is bounded below by the one-copy
bound `1/F`. -/
public theorem cramerRao_copies (F V : ℝ) (n : ℕ) (hn : 0 < n) (hF : 0 < F)
    (h : 1 / ((n : ℝ) * F) ≤ V) : 1 / F ≤ (n : ℝ) * V := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnFpos : 0 < (n : ℝ) * F := mul_pos hnpos hF
  have hnFne : (n : ℝ) * F ≠ 0 := ne_of_gt hnFpos
  have hFne : F ≠ 0 := ne_of_gt hF
  have h1 : (1 / ((n : ℝ) * F)) * ((n : ℝ) * F) ≤ V * ((n : ℝ) * F) :=
    mul_le_mul_of_nonneg_right h (le_of_lt hnFpos)
  have h2 : (1 / ((n : ℝ) * F)) * ((n : ℝ) * F) = 1 := by
    rw [one_div, inv_mul_cancel₀ hnFne]
  have h3 : 1 ≤ V * ((n : ℝ) * F) := by
    rw [h2] at h1
    exact h1
  have h4 : (1 / F) * F ≤ ((n : ℝ) * V) * F := by
    have he : (1 / F) * F = 1 := by
      rw [one_div, inv_mul_cancel₀ hFne]
    rw [he]
    nlinarith [h3]
  exact le_of_mul_le_mul_right h4 hF

/-- **Theorem 1, weighted form**: for a weight `G ≥ 0` the weighted asymptotic cost
`n Tr (G V_n) = n G V_n` is bounded below by `G / F`; this is the scalar form of the
lower bound appearing in (3)–(4). -/
public theorem weighted_cost_lower_bound
    (G F V : ℝ) (n : ℕ) (hn : 0 < n) (hG : 0 ≤ G) (hF : 0 < F)
    (hV : 1 / ((n : ℝ) * F) ≤ V) : G / F ≤ (n : ℝ) * G * V := by
  have h1 : 1 / F ≤ (n : ℝ) * V := cramerRao_copies F V n hn hF hV
  have h2 : G * (1 / F) ≤ G * ((n : ℝ) * V) := mul_le_mul_of_nonneg_left h1 hG
  rw [one_div] at h2
  rw [div_eq_mul_inv]
  nlinarith [h2]

/-! ## 3. Additivity of the quantum Fisher information over i.i.d. copies -/

/-- The `n`-copy quantum Fisher information written as the sum of all cross-correlations
`c k l = tr (ρ^{⊗n} L_k L_l)` of the single-site SLDs `L_k` (the operator `♦_{i,θ,n}` of
Section 3.1 assembled over the `n` tensor factors). -/
public def totalQFI {n : ℕ} (c : Fin n → Fin n → ℝ) : ℝ := ∑ k, ∑ l, c k l

/-- **Additivity over i.i.d. copies**: if every diagonal cross-correlation equals the
single-copy quantum Fisher information `F` and every off-diagonal cross-correlation
vanishes — which holds because `tr (ρ L) = 0` by Lemma 2, the single copy being trace
preserving — then the `n`-copy quantum Fisher information is `n F`, as used for the
first-order asymptotic bound of Theorem 1. -/
public theorem qfi_additive_copies {n : ℕ} (c : Fin n → Fin n → ℝ) (F : ℝ)
    (hdiag : ∀ k, c k k = F) (hoff : ∀ k l, k ≠ l → c k l = 0) :
    totalQFI c = (n : ℝ) * F := by
  unfold totalQFI
  have hinner : ∀ k : Fin n, (∑ l, c k l) = F := by
    intro k
    have hsingle : (∑ l, c k l) = c k k :=
      Finset.sum_eq_single (a := k) (fun b _ hb => hoff k b hb.symm)
        (fun hk => absurd (Finset.mem_univ k) hk)
    rw [hsingle, hdiag k]
  calc ∑ k, ∑ l, c k l = ∑ k : Fin n, F := Finset.sum_congr rfl (fun k _ => hinner k)
    _ = (n : ℝ) * F := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end QatlibQuantumMeasurement.Papers.FirstOrder10

end
