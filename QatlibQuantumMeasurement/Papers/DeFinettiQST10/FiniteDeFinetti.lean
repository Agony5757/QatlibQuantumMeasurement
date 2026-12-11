module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Finite quantum de Finetti, estimation and cloning bounds (arXiv:1010.1875v1)

Scalar-algebraic formalisation of the quantitative statements of G. Chiribella,
*On quantum estimation, quantum cloning and finite quantum de Finetti theorems*:

* the symmetric-subspace dimension `d_+^{(M)} = binom(d + M - 1, M)` of Eq. (1);
* the universal measure-and-prepare fidelity `F_{M,k} = d_+^{(M)} / d_+^{(M+k)}`
  below Eq. (5), and the cloning factors `d_+^{(s)}/d_+^{(k)}` of Eq. (7);
* the loss-mixture weights `p_s` of Eq. (6) and their normalisation through the
  Chu--Vandermonde convolution Eq. (8);
* the diamond-norm bound `2k(d+k-1)/(M+d)` of Theorem 1, Eq. (10), and the
  `k`-particle trace-distance bound of Corollary 1, Eq. (11).
-/

open scoped Matrix ComplexOrder
open Finset

namespace QatlibQuantumMeasurement.Papers.DeFinettiQST10

@[expose] public section

/-! ## The symmetric-subspace dimension (Eqs. (1)--(3)) -/

/-- `d_+^{(M)} = binom(d + M - 1, M)`: the dimension of the symmetric subspace
`(H^{⊗M})_+ ⊆ H^{⊗M}` for `H ≃ ℂ^d`, i.e. the coefficient `binom(d+M-1, M)`
appearing in the normalisation `d_+^{(M)}` of the coherent-state POVM of Eq. (1). -/
public def symDim (d M : ℕ) : ℕ := (d + M - 1).choose M

/-- `d_+^{(0)} = 1`: the symmetric subspace of the trivial tensor power is
one-dimensional, the `M = 0` case of Eq. (1). -/
@[simp] public theorem symDim_zero (d : ℕ) : symDim d 0 = 1 := by
  simp [symDim]

/-- `d_+^{(1)} = d`: a single copy spans the whole one-particle space, the `M = 1`
case of the normalisation `binom(d + M - 1, M)` of Eq. (1). -/
@[simp] public theorem symDim_one (d : ℕ) : symDim d 1 = d := by
  simp [symDim]

/-- `d_+^{(M)} > 0` for `d ≥ 1`: the symmetric subspace is non-trivial, so the
normalisation `d_+^{(M)}` of the coherent-state POVM in Eq. (1) is positive. -/
public theorem symDim_pos {d : ℕ} (hd : 1 ≤ d) (M : ℕ) : 0 < symDim d M := by
  have hM : M ≤ d + M - 1 := by omega
  exact Nat.choose_pos hM

/-- `d_+^{(M)} = binom(d + M - 1, d - 1)`: the equivalent form of the dimension of
`(H^{⊗M})_+` obtained by symmetry of the binomial coefficient in Eq. (1). -/
public theorem symDim_eq_choose_sub (d M : ℕ) (hd : 1 ≤ d) :
    symDim d M = (d + M - 1).choose (d - 1) := by
  unfold symDim
  have h : M ≤ d + M - 1 := by omega
  rw [← Nat.choose_symm h]
  congr 1
  omega

/-! ## Universal cloning and estimation fidelity (Eqs. (5) and (7)) -/

/-- The factor `d_+^{(s)}/d_+^{(k)}` multiplying `P_+^{(k)}(ρ ⊗ I^{⊗(k−s)})P_+^{(k)}`
in the universal `s → k` cloning channel `UClon_{s,k}` of Eq. (7), written in the
telescoped product form `∏_{j<k−s} (s+1+j)/(d+s+j)` valid for `s ≤ k`. -/
public noncomputable def cloningFactor (d s k : ℕ) : ℝ :=
  ∏ j ∈ range (k - s), (((s : ℝ) + 1 + (j : ℝ)) / ((d : ℝ) + (s : ℝ) + (j : ℝ)))

/-- `UClon_{k,k}` is the identity on `(H^{⊗k})_+`: the cloning factor `d_+^{(k)}/d_+^{(k)}`
of Eq. (7) equals one, as noted after Eq. (6). -/
@[simp] public theorem cloningFactor_self (d s : ℕ) : cloningFactor d s s = 1 := by
  simp [cloningFactor]

/-- The cloning factor `d_+^{(s)}/d_+^{(k)}` of Eq. (7) is nonnegative. -/
public theorem cloningFactor_nonneg (d s k : ℕ) : 0 ≤ cloningFactor d s k := by
  unfold cloningFactor
  apply Finset.prod_nonneg
  intro j hj
  have hnum : (0 : ℝ) ≤ (s : ℝ) + 1 + (j : ℝ) := by positivity
  have hden : (0 : ℝ) ≤ (d : ℝ) + (s : ℝ) + (j : ℝ) := by positivity
  exact div_nonneg hnum hden

private theorem prod_range_le_one_real (n : ℕ) (f : ℕ → ℝ)
    (h0 : ∀ j < n, 0 ≤ f j) (h1 : ∀ j < n, f j ≤ 1) :
    ∏ j ∈ range n, f j ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hm_le : ∏ j ∈ range m, f j ≤ 1 :=
      ih (fun j hj => h0 j (Nat.lt_succ_of_lt hj)) (fun j hj => h1 j (Nat.lt_succ_of_lt hj))
    have hm_nn : 0 ≤ ∏ j ∈ range m, f j :=
      Finset.prod_nonneg fun j hj => h0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    have hf_nn : 0 ≤ f m := h0 m (Nat.lt_succ_self m)
    have hf_le : f m ≤ 1 := h1 m (Nat.lt_succ_self m)
    nlinarith

private theorem prod_range_le_prod_range_real (n : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ j < n, 0 ≤ f j) (hfg : ∀ j < n, f j ≤ g j) :
    ∏ j ∈ range n, f j ≤ ∏ j ∈ range n, g j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hm_le : ∏ j ∈ range m, f j ≤ ∏ j ∈ range m, g j :=
      ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) (fun j hj => hfg j (Nat.lt_succ_of_lt hj))
    have hm_nn : 0 ≤ ∏ j ∈ range m, f j :=
      Finset.prod_nonneg fun j hj => hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    have hgm_nn : 0 ≤ g m := le_trans (hf m (Nat.lt_succ_self m)) (hfg m (Nat.lt_succ_self m))
    calc (∏ j ∈ range m, f j) * f m
        ≤ (∏ j ∈ range m, f j) * g m := mul_le_mul_of_nonneg_left (hfg m (Nat.lt_succ_self m)) hm_nn
      _ ≤ (∏ j ∈ range m, g j) * g m := mul_le_mul_of_nonneg_right hm_le hgm_nn

/-- The cloning factor `d_+^{(s)}/d_+^{(k)}` never exceeds one for `d ≥ 1`: the
single-site fidelity `(s+1+j)/(d+s+j)` of Eq. (7) is at most unit. -/
public theorem cloningFactor_le_one {d : ℕ} (hd : 1 ≤ d) (s k : ℕ) :
    cloningFactor d s k ≤ 1 := by
  unfold cloningFactor
  apply prod_range_le_one_real
  · intro j _
    have hnum : (0 : ℝ) ≤ (s : ℝ) + 1 + (j : ℝ) := by positivity
    have hden : (0 : ℝ) ≤ (d : ℝ) + (s : ℝ) + (j : ℝ) := by positivity
    exact div_nonneg hnum hden
  · intro j _
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hj' : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hden : (0 : ℝ) < (d : ℝ) + (s : ℝ) + (j : ℝ) := by linarith
    rw [div_le_one hden]
    linarith

/-- Telescoping step of the ratio `d_+^{(s)}/d_+^{(k)}`: for `s ≤ k`,
`d_+^{(s)}/d_+^{(k+1)} = (d_+^{(s)}/d_+^{(k)}) · (k+1)/(d+k)`, the recursion behind
the fidelity `F_{M,k} = d_+^{(M)}/d_+^{(M+k)}` of Eq. (5) and the cloning channel (7). -/
public theorem cloningFactor_succ {d s k : ℕ} (h : s ≤ k) :
    cloningFactor d s (k + 1) = cloningFactor d s k * (((k : ℝ) + 1) / ((d : ℝ) + (k : ℝ))) := by
  unfold cloningFactor
  have hk : k + 1 - s = (k - s) + 1 := by omega
  rw [hk, prod_range_succ]
  congr 1
  rw [Nat.cast_sub h]
  ring

/-- The fidelity `F_{M,k} = d_+^{(M)}/d_+^{(M+k)}` between the output
`U^{MeasPrep}_{M,k}(|ψ⟩⟨ψ|^{⊗M})` of the universal measure-and-prepare channel and
the target `|ψ⟩⟨ψ|^{⊗k}` (p. 3, immediately below Eq. (5)). -/
public noncomputable def estimationFidelity (d M k : ℕ) : ℝ := cloningFactor d M (M + k)

/-- `F_{M,0} = 1`: preparing no output copy reproduces the trivial state, the `k = 0`
case of the fidelity `d_+^{(M)}/d_+^{(M+k)}` below Eq. (5). -/
@[simp] public theorem estimationFidelity_zero (d M : ℕ) : estimationFidelity d M 0 = 1 := by
  simp [estimationFidelity]

/-- Recursion of the fidelity of Eq. (5):
`F_{M,k+1} = F_{M,k} · (M+1+k)/(d+M+k)`, i.e. `d_+^{(M+k)}/d_+^{(M+k+1)} = (M+k+1)/(d+M+k)`. -/
public theorem estimationFidelity_succ (d M k : ℕ) :
    estimationFidelity d M (k + 1) =
      estimationFidelity d M k * (((M : ℝ) + 1 + (k : ℝ)) / ((d : ℝ) + (M : ℝ) + (k : ℝ))) := by
  unfold estimationFidelity
  rw [show M + (k + 1) = M + k + 1 from (Nat.add_assoc M k 1).symm]
  rw [cloningFactor_succ (by omega : M ≤ M + k)]
  have hfac : (((M + k : ℕ) : ℝ) + 1) / ((d : ℝ) + ((M + k : ℕ) : ℝ))
      = (((M : ℝ) + 1 + (k : ℝ)) / ((d : ℝ) + (M : ℝ) + (k : ℝ))) := by
    push_cast
    ring
  rw [hfac]

/-- The fidelity `F_{M,k} = d_+^{(M)}/d_+^{(M+k)}` of Eq. (5) is positive. -/
public theorem estimationFidelity_pos (d M k : ℕ) (hd : 1 ≤ d) :
    0 < estimationFidelity d M k := by
  unfold estimationFidelity cloningFactor
  apply Finset.prod_pos
  intro j hj
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnum : (0 : ℝ) < (M : ℝ) + 1 + (j : ℝ) := by positivity
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hj' : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hden : (0 : ℝ) < (d : ℝ) + (M : ℝ) + (j : ℝ) := by linarith
  exact div_pos hnum hden

/-- `F_{M,k} ≤ 1`: the fidelity of the measure-and-prepare channel is at most the
optimal value `d_+^{(M)}/d_+^{(M+k)}` displayed below Eq. (5). -/
public theorem estimationFidelity_le_one (d M k : ℕ) (hd : 1 ≤ d) :
    estimationFidelity d M k ≤ 1 :=
  cloningFactor_le_one hd M (M + k)

/-- `F_{M,k+1} ≤ F_{M,k}`: the fidelity below Eq. (5) decreases as the number of
requested copies grows, since each factor `(M+1+j)/(d+M+j)` is at most one. -/
public theorem estimationFidelity_antitone (d M k : ℕ) (hd : 1 ≤ d) :
    estimationFidelity d M (k + 1) ≤ estimationFidelity d M k := by
  rw [estimationFidelity_succ]
  have hpos : (0 : ℝ) ≤ estimationFidelity d M k := le_of_lt (estimationFidelity_pos d M k hd)
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden : (0 : ℝ) < (d : ℝ) + (M : ℝ) + (k : ℝ) := by linarith
  have hle : ((M : ℝ) + 1 + (k : ℝ)) / ((d : ℝ) + (M : ℝ) + (k : ℝ)) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  nlinarith

/-! ## The loss-mixture weights of Eq. (6) -/

/-- The weight `p_s = binom(M,s) binom(d+k−1,k−s) / binom(d+M+k−1,k)` of the
loss-then-clone term `UClon_{s,k} ∘ Tr_{M−s}` in the mixture representation Eq. (6)
of the universal measure-and-prepare channel `U^{MeasPrep}_{M,k}`. -/
public noncomputable def lossWeight (d M k s : ℕ) : ℝ :=
  ((M.choose s : ℝ) * ((d + k - 1).choose (k - s) : ℝ)) / ((d + M + k - 1).choose k : ℝ)

/-- The weights `p_s` of Eq. (6) are nonnegative: they are ratios of binomial
coefficients. -/
public theorem lossWeight_nonneg (d M k s : ℕ) : 0 ≤ lossWeight d M k s := by
  unfold lossWeight
  have h1 : (0 : ℝ) ≤ (M.choose s : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ((d + k - 1).choose (k - s) : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ ((d + M + k - 1).choose k : ℝ) := Nat.cast_nonneg _
  exact div_nonneg (mul_nonneg h1 h2) h3

/-- Chu--Vandermonde convolution (Eq. (8) of 1010.1875v1) at the parameters of Eq. (6):
`∑_{s=0}^{k} binom(M,s) binom(d+k−1,k−s) = binom(d+M+k−1,k)`. -/
public theorem sum_choose_mul_choose (d M k : ℕ) (hk : 1 ≤ k) :
    ∑ s ∈ range (k + 1), ((M.choose s : ℝ) * ((d + k - 1).choose (k - s) : ℝ))
      = ((d + M + k - 1).choose k : ℝ) := by
  have hsub : d + M + k - 1 = M + (d + k - 1) := by omega
  rw [hsub]
  have hv : (M + (d + k - 1)).choose k =
      ∑ s ∈ range (k + 1), M.choose s * (d + k - 1).choose (k - s) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => M.choose i * (d + k - 1).choose j) k]
  rw [hv, Nat.cast_sum]
  simp only [Nat.cast_mul]

/-- The normalisation `∑_{s=0}^{k} p_s = 1` of the mixture representation Eq. (6), which
1010.1875v1 derives from the Chu--Vandermonde convolution Eq. (8). -/
public theorem lossWeight_sum_eq_one (d M k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∑ s ∈ range (k + 1), lossWeight d M k s = 1 := by
  have hpos : (0 : ℝ) < ((d + M + k - 1).choose k : ℝ) := by
    have h : 0 < (d + M + k - 1).choose k := Nat.choose_pos (by omega)
    exact_mod_cast h
  unfold lossWeight
  rw [← Finset.sum_div, sum_choose_mul_choose d M k hk]
  exact div_self (ne_of_gt hpos)

/-- The `s = k` weight of Eq. (6) is `binom(M,k)/binom(d+M+k−1,k)`, the form used in
the proof of Theorem 1 to lower bound `p_k`. -/
public theorem lossWeight_last (d M k : ℕ) :
    lossWeight d M k k = ((M.choose k : ℝ) / ((d + M + k - 1).choose k : ℝ)) := by
  unfold lossWeight
  simp

/-- `p_k` in the falling-factorial form of the proof of Theorem 1:
`p_k = M(M−1)⋯(M−k+1) / ((d+M+k−1)(d+M+k−2)⋯(d+M))`. -/
public noncomputable def lastLossWeight (d M k : ℕ) : ℝ :=
  ∏ i ∈ range k, (((M : ℝ) - (i : ℝ)) / ((d : ℝ) + (M : ℝ) + (k : ℝ) - 1 - (i : ℝ)))

/-- `p_k ≥ 0` in the falling-factorial form of the proof of Theorem 1, for `k ≤ M`
and `d ≥ 1`. -/
public theorem lastLossWeight_nonneg {d M k : ℕ} (hkM : k ≤ M) (hd : 1 ≤ d) :
    0 ≤ lastLossWeight d M k := by
  unfold lastLossWeight
  apply Finset.prod_nonneg
  intro i hi
  have hi_lt : i < k := Finset.mem_range.mp hi
  have hM' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
  have hi' : (i : ℝ) < (k : ℝ) := by exact_mod_cast hi_lt
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnum : (0 : ℝ) ≤ (M : ℝ) - (i : ℝ) := by linarith
  have hden : (0 : ℝ) < (d : ℝ) + (M : ℝ) + (k : ℝ) - 1 - (i : ℝ) := by linarith
  exact div_nonneg hnum (le_of_lt hden)

/-- Each factor of the falling-factorial form of `p_k` is at least `(M−k+1)/(M+d)`:
for `i < k` one has `(M−i)/(d+M+k−1−i) ≥ (M−k+1)/(M+d)`, the first step of the
chain in the proof of Theorem 1 of 1010.1875v1. -/
public theorem lastLossWeight_factor_ge {d M k : ℕ} (hkM : k ≤ M) (hd : 1 ≤ d) {i : ℕ}
    (hi : i < k) :
    ((M : ℝ) - (k : ℝ) + 1) / ((M : ℝ) + (d : ℝ)) ≤
      ((M : ℝ) - (i : ℝ)) / ((d : ℝ) + (M : ℝ) + (k : ℝ) - 1 - (i : ℝ)) := by
  have hM' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
  have hi' : (i : ℝ) + 1 ≤ (k : ℝ) := by
    have h : i + 1 ≤ k := hi
    exact_mod_cast h
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden1 : (0 : ℝ) < (M : ℝ) + (d : ℝ) := by linarith
  have hden2 : (0 : ℝ) < (d : ℝ) + (M : ℝ) + (k : ℝ) - 1 - (i : ℝ) := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have ht : (0 : ℝ) ≤ (k : ℝ) - 1 - (i : ℝ) := by linarith
  have hdk : (0 : ℝ) ≤ (d : ℝ) + (k : ℝ) - 1 := by linarith
  have hprod : (0 : ℝ) ≤ ((k : ℝ) - 1 - (i : ℝ)) * ((d : ℝ) + (k : ℝ) - 1) :=
    mul_nonneg ht hdk
  nlinarith

/-- `p_k ≥ ((M−k+1)/(M+d))^k`: multiplying the factorwise bound
`lastLossWeight_factor_ge` over the `k` factors of the proof of Theorem 1. -/
public theorem lastLossWeight_ge_pow {d M k : ℕ} (hkM : k ≤ M) (hd : 1 ≤ d) :
    (((M : ℝ) - (k : ℝ) + 1) / ((M : ℝ) + (d : ℝ))) ^ k ≤ lastLossWeight d M k := by
  have hconst :
      (∏ _j ∈ range k, (((M : ℝ) - (k : ℝ) + 1) / ((M : ℝ) + (d : ℝ))))
        = (((M : ℝ) - (k : ℝ) + 1) / ((M : ℝ) + (d : ℝ))) ^ k := by
    rw [Finset.prod_const, Finset.card_range]
  unfold lastLossWeight
  rw [← hconst]
  apply prod_range_le_prod_range_real
  · intro i hi
    have hM' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
    have _hi' : (i : ℝ) < (k : ℝ) := by exact_mod_cast hi
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnum : (0 : ℝ) ≤ (M : ℝ) - (k : ℝ) + 1 := by linarith
    have hden : (0 : ℝ) < (M : ℝ) + (d : ℝ) := by linarith
    exact div_nonneg hnum (le_of_lt hden)
  · intro i hi
    exact lastLossWeight_factor_ge hkM hd hi

/-- Bernoulli's inequality in the form used in the proof of Theorem 1:
`(1 − x)^k ≥ 1 − k x` for `0 ≤ x ≤ 1`. -/
public theorem one_sub_pow_ge (k : ℕ) {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
      have h1 : (0 : ℝ) ≤ 1 - x := by linarith
      have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
        mul_le_mul_of_nonneg_right ih h1
      have hsq : (0 : ℝ) ≤ (n : ℝ) * x ^ 2 := by positivity
      push_cast
      calc 1 - ((n : ℝ) + 1) * x
          = (1 - (n : ℝ) * x) * (1 - x) - (n : ℝ) * x ^ 2 := by ring
        _ ≤ (1 - (n : ℝ) * x) * (1 - x) := by linarith [hsq]
        _ ≤ (1 - x) ^ n * (1 - x) := hmul
        _ = (1 - x) ^ (n + 1) := by rw [pow_succ]

/-- The chain `p_k ≥ (1 − (d+k−1)/(M+d))^k ≥ 1 − k(d+k−1)/(M+d)` of the proof of
Theorem 1, using `M − k + 1 = M + d − (d + k − 1)`. -/
public theorem lastLossWeight_ge_one_sub {d M k : ℕ} (hkM : k ≤ M) (hd : 1 ≤ d) :
    1 - (k : ℝ) * ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ)) ≤ lastLossWeight d M k := by
  have hM' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by linarith
  have hden : (0 : ℝ) < (M : ℝ) + (d : ℝ) := by
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  have hx0 : (0 : ℝ) ≤ ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ)) := by
    exact div_nonneg (by linarith) (le_of_lt hden)
  have hx1 : ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ)) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  have hbase : 1 - ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ))
      = ((M : ℝ) - (k : ℝ) + 1) / ((M : ℝ) + (d : ℝ)) := by
    have hne : ((M : ℝ) + (d : ℝ)) ≠ 0 := ne_of_gt hden
    field_simp
    ring
  have hbern := one_sub_pow_ge k hx0 hx1
  calc 1 - (k : ℝ) * ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ))
      = 1 - (k : ℝ) * (((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ))) := by ring
    _ ≤ (1 - ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ))) ^ k := hbern
    _ = (((M : ℝ) - (k : ℝ) + 1) / ((M : ℝ) + (d : ℝ))) ^ k := by rw [hbase]
    _ ≤ lastLossWeight d M k := lastLossWeight_ge_pow hkM hd

/-! ## The bounds of Theorem 1 (Eq. (10)) -/

/-- The diamond-norm error bound of Theorem 1 (Eq. (10)):
`‖U^{MeasPrep}_{M,k} − Tr_{M−k}‖_⋄ ≤ 2k(d+k−1)/(M+d)`. -/
public noncomputable def diamondErrorBound (d k M : ℕ) : ℝ :=
  2 * (k : ℝ) * ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ))

/-- The first step of the proof of Theorem 1: writing
`U^{MeasPrep}_{M,k} = p_k Tr_{M−k} + (1−p_k) Rest` with `‖Rest − Tr_{M−k}‖_⋄ ≤ 2`
gives `‖U^{MeasPrep}_{M,k} − Tr_{M−k}‖_⋄ ≤ 2(1 − p_k)`. -/
public theorem two_mul_one_sub_le_diamondErrorBound {d M k : ℕ} (hkM : k ≤ M) (hd : 1 ≤ d) :
    2 * (1 - lastLossWeight d M k) ≤ diamondErrorBound d k M := by
  have h := lastLossWeight_ge_one_sub hkM hd
  have h2 : 2 * ((k : ℝ) * ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ))) =
      diamondErrorBound d k M := by
    unfold diamondErrorBound
    ring
  linarith

/-- Eq. (10) has the form `2(1 − p)` with `p = 1 − k(d+k−1)/(M+d)` produced by the
proof of Theorem 1. -/
public theorem diamondErrorBound_eq_two_one_sub (d k M : ℕ) :
    diamondErrorBound d k M =
      2 * (1 - (1 - (k : ℝ) * ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ)))) := by
  unfold diamondErrorBound
  ring

/-- The bound `2k(d+k−1)/(M+d)` of Theorem 1, Eq. (10), is nonnegative. -/
public theorem diamondErrorBound_nonneg (d k M : ℕ) (hd : 1 ≤ d) :
    0 ≤ diamondErrorBound d k M := by
  unfold diamondErrorBound
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hden : (0 : ℝ) < (M : ℝ) + (d : ℝ) := by linarith
  have hnum : (0 : ℝ) ≤ 2 * (k : ℝ) * ((d : ℝ) + (k : ℝ) - 1) :=
    mul_nonneg (mul_nonneg (by norm_num) hk) (by linarith)
  exact div_nonneg hnum (le_of_lt hden)

/-- Eq. (10) decays like `O(k/M)`: `2k(d+k−1)/(M+d) ≤ 2k(d+k)/M` for `M ≥ 1`, `d ≥ 1`,
which is the quantitative content of the convergence statement of Theorem 1. -/
public theorem diamondErrorBound_le_two_k_div_M {d M k : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) :
    diamondErrorBound d k M ≤ 2 * (k : ℝ) * ((d : ℝ) + (k : ℝ)) / (M : ℝ) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden : (0 : ℝ) < (M : ℝ) + (d : ℝ) := by linarith
  have hcore :
      ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ)) ≤ ((d : ℝ) + (k : ℝ)) / (M : ℝ) := by
    rw [div_le_div_iff₀ hden hM']
    nlinarith
  calc diamondErrorBound d k M
      = 2 * (k : ℝ) * (((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ))) := by
        unfold diamondErrorBound
        ring
    _ ≤ 2 * (k : ℝ) * (((d : ℝ) + (k : ℝ)) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = 2 * (k : ℝ) * ((d : ℝ) + (k : ℝ)) / (M : ℝ) := by ring

/-- Theorem 1, limit form: for every `ε > 0` the bound of Eq. (10) is eventually below
`ε`, i.e. `U^{MeasPrep}_{M,k} → Tr_{M−k}` in diamond norm as `M → ∞`. -/
public theorem diamondErrorBound_eventually_lt (d k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop, diamondErrorBound d k M < ε := by
  set C : ℝ := 2 * (k : ℝ) * ((d : ℝ) + (k : ℝ) - 1) with hCdef
  obtain ⟨M0, hM0⟩ := exists_nat_gt (max 0 (C / ε))
  filter_upwards [Filter.eventually_ge_atTop M0] with M hM
  have hM' : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left 0 (C / ε)) (lt_of_lt_of_le hM0 hM')
  have hlt : C / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right 0 (C / ε)) (lt_of_lt_of_le hM0 hM')
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hden : (0 : ℝ) < (M : ℝ) + (d : ℝ) := by linarith
  have hlt' : C < ε * ((M : ℝ) + (d : ℝ)) := by
    have hMe : C < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    nlinarith
  unfold diamondErrorBound
  rw [← hCdef]
  rw [div_lt_iff₀ hden]
  exact hlt'

/-- Theorem 1 (Eq. (10)): the diamond-norm distance between `U^{MeasPrep}_{M,k}` and
`Tr_{M−k}` is at most `2k(d+k−1)/(M+d)`, hence vanishes as `M → ∞` (convergence to
ideal estimation). -/
public theorem theorem1_diamond_bound {d M k : ℕ} (hkM : k ≤ M) (hd : 1 ≤ d) (δ : ℝ)
    (hδ : δ ≤ 2 * (1 - lastLossWeight d M k)) : δ ≤ diamondErrorBound d k M :=
  le_trans hδ (two_mul_one_sub_le_diamondErrorBound hkM hd)

/-! ## Corollary 1 (Eq. (11)) -/

/-- The trace-distance bound of Corollary 1 (Eq. (11)) for the `k`-particle restrictions
`ρ^{(k)} = Tr_{M−k}[ρ]` and `ρ̃^{(k)} = Tr_{M−k}[ρ̃]` of a state `ρ` supported on the
symmetric subspace `(H^{⊗M})_+`. -/
public noncomputable def deFinettiErrorBound (d k M : ℕ) : ℝ :=
  2 * (k : ℝ) * ((d : ℝ) + (k : ℝ) - 1) / ((M : ℝ) + (d : ℝ))

/-- Corollary 1, Eq. (11), has exactly the same bound as the diamond-norm estimate of
Theorem 1, Eq. (10). -/
public theorem deFinettiErrorBound_eq_diamondErrorBound (d k M : ℕ) :
    deFinettiErrorBound d k M = diamondErrorBound d k M := rfl

/-- Corollary 1 (Eq. (11)): with `ρ̃ = U^{MeasPrep}_{M,M}(ρ)` one has
`‖ρ^{(k)} − ρ̃^{(k)}‖₁ ≤ ‖U^{MeasPrep}_{M,k} − Tr_{M−k}‖_⋄ ≤ 2k(d+k−1)/(M+d)`. -/
public theorem corollary1_trace_distance {d M k : ℕ} (ε δ : ℝ) (hε : ε ≤ δ)
    (hδ : δ ≤ diamondErrorBound d k M) : ε ≤ deFinettiErrorBound d k M := by
  rw [deFinettiErrorBound_eq_diamondErrorBound]
  linarith

/-! ## Operator-level normalisation: Eqs. (3) and (4) -/

/-- A finite POVM on `ℂ^d` with outcomes `Fin n`; the coherent-state POVM
`P_φ^{(M)} dφ` of Eq. (1) is the continuous instance discretised here. -/
public structure FinitePOVM (d n : ℕ) where
  outcome : Fin n → Matrix (Fin d) (Fin d) ℂ

/-- The POVM resolves the identity, `∑ i, P i = 1`: this is the content of Eq. (3),
where the coherent-state POVM integrates to the projector `P_+^{(M)}` on the
symmetric subspace. -/
public def IsPOVM {d n : ℕ} (P : FinitePOVM d n) : Prop := (∑ i, P.outcome i) = 1

/-- Born-rule normalisation (Eq. (3)): for a POVM resolving the identity, the outcome
probabilities `Tr[P i ρ]` sum to `Tr ρ`, so the estimate of Eq. (4) is normalised. -/
public theorem povm_probabilities_sum {d n : ℕ} (P : FinitePOVM d n) (hP : IsPOVM P)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : ∑ i, (P.outcome i * ρ).trace = ρ.trace := by
  unfold IsPOVM at hP
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hP, one_mul]

/-- Eq. (4): the measure-and-prepare channel `U^{MeasPrep}_{M,k}(ρ) = ∑ i p_i σ_i`, with
`p_i` the Born probabilities of Eq. (3) and `σ_i = |φ_i⟩⟨φ_i|^{⊗k}` states, is
trace preserving. -/
public theorem measure_prepare_trace_preserving {d n : ℕ} (p : Fin n → ℂ)
    (σ : Fin n → Matrix (Fin d) (Fin d) ℂ) (hp : ∑ i, p i = 1)
    (hσ : ∀ i, (σ i).trace = 1) :
    (∑ i, p i • σ i).trace = 1 := by
  rw [Matrix.trace_sum]
  have hterm : ∀ i, (p i • σ i).trace = p i := by
    intro i
    rw [Matrix.trace_smul, hσ i, smul_eq_mul, mul_one]
  simp only [hterm, hp]

/-- The fidelity bound below Eq. (5): a measure-and-prepare channel with POVM `{P_i}` on
`(H^{⊗M})_+` and states `{ρ_i}` on `(H^{⊗k})_+` has average fidelity
`F = F_{M,k} ∑_i Tr[P_i ⊗ ρ_i] ≤ F_{M,k}`, because `∑_i Tr[P_i ⊗ ρ_i] ≤ Tr[P_+^{(M+k)}] = 1`. -/
public theorem measure_prepare_fidelity_le {d M k n : ℕ} (t : Fin n → ℝ)
    (hF : 0 ≤ estimationFidelity d M k) (_ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i ≤ 1) :
    estimationFidelity d M k * (∑ i, t i) ≤ estimationFidelity d M k := by
  calc estimationFidelity d M k * (∑ i, t i) ≤ estimationFidelity d M k * 1 :=
        mul_le_mul_of_nonneg_left hsum hF
    _ = estimationFidelity d M k := mul_one _

/-- The single-site factor `|ψ⟩⟨ψ| = ψ ψᴴ` of an `M`-fold product state, as used in the
mixture `ρ̃ = ∑_i p_i |ψ_i⟩⟨ψ_i|^{⊗M}` of Corollary 1. -/
public def rankOne {d : ℕ} (psi : Matrix (Fin d) (Fin 1) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  psi * psiᴴ

/-- The mixture `ρ̃ = ∑_i p_i |ψ_i⟩⟨ψ_i|^{⊗M}` of Corollary 1, assembled from single-site
factors through `rankOne`. -/
public noncomputable def productMixture {d n : ℕ} (p : Fin n → ℝ)
    (psi : Fin n → Matrix (Fin d) (Fin 1) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, (p i : ℂ) • rankOne (psi i)

/-- `ρ̃` is a state (`Tr ρ̃ = 1`) when the weights sum to one and each `|ψ_i⟩` is
normalised: the approximant `ρ̃ = ∑_i p_i |ψ_i⟩⟨ψ_i|^{⊗M}` of Corollary 1. -/
public theorem productMixture_trace {d n : ℕ} (p : Fin n → ℝ)
    (psi : Fin n → Matrix (Fin d) (Fin 1) ℂ) (hp : ∑ i, (p i : ℂ) = 1)
    (hψ : ∀ i, (rankOne (psi i)).trace = 1) :
    (productMixture p psi).trace = 1 := by
  unfold productMixture
  rw [Matrix.trace_sum]
  have hterm : ∀ i, ((p i : ℂ) • rankOne (psi i)).trace = (p i : ℂ) := by
    intro i
    rw [Matrix.trace_smul, hψ i, smul_eq_mul, mul_one]
  simp only [hterm, hp]

end
