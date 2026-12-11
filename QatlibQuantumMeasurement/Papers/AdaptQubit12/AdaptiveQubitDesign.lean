module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adaptive experimental design for one-qubit state estimation (arXiv:1203.3391v2)

Algebraic core of T. Sugiyama, P. S. Turner, and M. Murao,
*Adaptive experimental design for one-qubit state estimation with finite data based on a
statistical update criterion*, arXiv:1203.3391v2 (18 May 2012):

* Bloch-vector representation of 1-qubit mixed states (`‖s‖ ≤ 1`, interior `‖s‖ < 1`) and
  rank-1 projective measurements `Π_±(a) = (1/2)(I ± a · σ)` (Eq. (16));
* Born measurement probabilities `p_±(a|s) = (1 ± a · s) / 2`, nonnegativity, normalization,
  and axis-inversion symmetry;
* 1-qubit squared Hilbert–Schmidt loss `Δ_HS(s, s') = (1/4) ‖s - s'‖²` (Eqs. (17)–(18)) and
  infidelity `Δ_IF(s, s') = (1/2)(1 - s · s' - √(1 - ‖s‖²) √(1 - ‖s'‖²))` (Eqs. (19)–(20)),
  including nonnegativity via Cauchy–Schwarz, symmetry, pure-state coincidence `Δ_IF = Δ_HS`,
  and the general lower bound `Δ_HS ≤ Δ_IF`;
* Single-measurement Fisher information matrix `F(a, s) = (1 / (1 - (a · s)²)) a aᵀ` (Eq. (12)),
  positive semidefiniteness, additivity of the conditional Fisher matrix `F̃_{n+1}` (Eq. (11)),
  and the exact Sherman–Morrison rank-1 inverse/trace update formula powering the analytic
  A-optimality criterion (Eqs. (14)–(15), Sec. III);
* Two-step adaptive copy split `N = N_1st + N_2nd` (Eq. (21)) and asymptotic scaling comparison
  `N⁻¹ ≤ N⁻³/⁴` (Sec. I & II.D).
-/

namespace QatlibQuantumMeasurement.Papers.AdaptQubit12

/-! ## 1-qubit Bloch geometry and projective measurement probabilities (Eq. (16)) -/

/-- A 3D Bloch vector `s ∈ ℝ³`. -/
public abbrev BlochVec := Fin 3 → ℝ

/-- Euclidean inner product `u · v = ∑_{i=1}^3 u_i v_i` on `ℝ³`. -/
public def dot3 (u v : BlochVec) : ℝ := ∑ i : Fin 3, u i * v i

/-- Squared Euclidean norm `‖u‖² = u · u` on `ℝ³`. -/
public def normSq3 (u : BlochVec) : ℝ := dot3 u u

/-- Symmetry of the 3D inner product: `u · v = v · u`. -/
public theorem dot3_comm (u v : BlochVec) : dot3 u v = dot3 v u := by
  unfold dot3
  exact Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

/-- Nonnegativity of the squared Bloch norm: `0 ≤ ‖u‖²`. -/
public theorem normSq3_nonneg (u : BlochVec) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- Cauchy–Schwarz inequality on `ℝ³`: `(u · v)² ≤ ‖u‖² · ‖v‖²`. -/
public theorem dot3_sq_le_normSq3_mul (u v : BlochVec) :
    dot3 u v ^ 2 ≤ normSq3 u * normSq3 v := by
  unfold normSq3
  unfold dot3
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) u v
  simpa only [sq] using h

/-- For a valid Bloch vector (`‖s‖² ≤ 1`) and unit measurement axis (`‖a‖² = 1`),
`(a · s)² ≤ ‖s‖² ≤ 1` and `|a · s| ≤ 1` (Eq. (16)). -/
public theorem dot3_sq_le_of_unit_axis {a s : BlochVec} (ha : normSq3 a = 1) :
    dot3 a s ^ 2 ≤ normSq3 s := by
  have h := dot3_sq_le_normSq3_mul a s
  rw [ha, one_mul] at h
  exact h

/-- Born probability of the `+` outcome when measuring `ρ(s)` along axis `a`:
`p_+(a|s) = (1 + a · s) / 2` (Eq. (16)). -/
public noncomputable def bornProbPlus (a s : BlochVec) : ℝ := (1 + dot3 a s) / 2

/-- Born probability of the `-` outcome when measuring `ρ(s)` along axis `a`:
`p_-(a|s) = (1 - a · s) / 2` (Eq. (16)). -/
public noncomputable def bornProbMinus (a s : BlochVec) : ℝ := (1 - dot3 a s) / 2

/-- Normalization of the binary projective measurement: `p_+(a|s) + p_-(a|s) = 1` (Eq. (16)). -/
public theorem bornProb_sum_eq_one (a s : BlochVec) :
    bornProbPlus a s + bornProbMinus a s = 1 := by
  unfold bornProbPlus bornProbMinus
  ring

/-- Axis-flip symmetry: `p_-(a|s) = p_+(-a|s)` (Eq. (16)). -/
public theorem bornProbMinus_eq_neg_axis (a s : BlochVec) :
    bornProbMinus a s = bornProbPlus (fun i => -a i) s := by
  unfold bornProbMinus bornProbPlus dot3
  have h : ∑ i : Fin 3, (-a i) * s i = -(∑ i : Fin 3, a i * s i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  ring

/-- Nonnegativity of Born probabilities on the Bloch ball (`‖a‖² = 1`, `‖s‖² ≤ 1`) (Eq. (16)). -/
public theorem bornProb_nonneg {a s : BlochVec} (ha : normSq3 a = 1) (hs : normSq3 s ≤ 1) :
    0 ≤ bornProbPlus a s ∧ 0 ≤ bornProbMinus a s := by
  have hsq : dot3 a s ^ 2 ≤ 1 := le_trans (dot3_sq_le_of_unit_axis ha) hs
  have habs : -1 ≤ dot3 a s ∧ dot3 a s ≤ 1 := by
    constructor <;> nlinarith
  unfold bornProbPlus bornProbMinus
  constructor <;> linarith

/-- Strict positivity of Born probabilities on the interior Bloch ball (`‖s‖² < 1`, Sec. II.D):
`0 < p_+(a|s)` and `0 < p_-(a|s)`, ensuring `1 - (a · s)² > 0` so the Fisher matrix is finite. -/
public theorem bornProb_pos_interior {a s : BlochVec} (ha : normSq3 a = 1) (hs : normSq3 s < 1) :
    0 < bornProbPlus a s ∧ 0 < bornProbMinus a s := by
  have hsq : dot3 a s ^ 2 < 1 := lt_of_le_of_lt (dot3_sq_le_of_unit_axis ha) hs
  have hlt : -1 < dot3 a s ∧ dot3 a s < 1 := by
    constructor <;> nlinarith
  unfold bornProbPlus bornProbMinus
  constructor <;> linarith

/-- Product identity for binary projective outcomes:
`4 · p_+(a|s) · p_-(a|s) = 1 - (a · s)²` (denominator of the 1-qubit Fisher matrix, Eq. (12)). -/
public theorem four_mul_bornProb_prod (a s : BlochVec) :
    4 * bornProbPlus a s * bornProbMinus a s = 1 - dot3 a s ^ 2 := by
  unfold bornProbPlus bornProbMinus
  ring

/-! ## 1-qubit loss functions: Hilbert–Schmidt distance and infidelity (Eqs. (17)–(20)) -/

/-- Squared Hilbert–Schmidt distance on the 1-qubit Bloch ball:
`Δ_HS(s, s') = (1/4) ‖s - s'‖²` (Eqs. (17)–(18)). -/
public noncomputable def lossHS (s s' : BlochVec) : ℝ :=
  (1 / 4) * normSq3 (fun i => s i - s' i)

/-- Infidelity on the 1-qubit Bloch ball:
`Δ_IF(s, s') = (1/2) (1 - s · s' - √(1 - ‖s‖²) √(1 - ‖s'‖²))` (Eqs. (19)–(20)). -/
public noncomputable def lossIF (s s' : BlochVec) : ℝ :=
  (1 / 2) * (1 - dot3 s s' - Real.sqrt (1 - normSq3 s) * Real.sqrt (1 - normSq3 s'))

/-- Nonnegativity of `Δ_HS(s, s')` (Eq. (18)). -/
public theorem lossHS_nonneg (s s' : BlochVec) : 0 ≤ lossHS s s' := by
  unfold lossHS
  exact mul_nonneg (by norm_num) (normSq3_nonneg _)

/-- Zero-on-diagonal property `Δ_HS(s, s) = 0` (Eq. (18)). -/
public theorem lossHS_self (s : BlochVec) : lossHS s s = 0 := by
  unfold lossHS normSq3 dot3
  simp

/-- Symmetry `Δ_HS(s, s') = Δ_HS(s', s)` (Eq. (18)). -/
public theorem lossHS_symm (s s' : BlochVec) : lossHS s s' = lossHS s' s := by
  unfold lossHS normSq3 dot3
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Separation `Δ_HS(s, s') = 0 → s = s'` (Eq. (18)). -/
public theorem lossHS_eq_zero_iff (s s' : BlochVec) : lossHS s s' = 0 ↔ s = s' := by
  constructor
  · intro h
    unfold lossHS normSq3 dot3 at h
    have hsum : ∑ i : Fin 3, (s i - s' i) * (s i - s' i) = 0 := by linarith
    funext i
    have hi : (s i - s' i) * (s i - s' i) = 0 := by
      by_contra hne
      have hpos : 0 < (s i - s' i) * (s i - s' i) :=
        lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm hne)
      have hsumpos : 0 < ∑ j : Fin 3, (s j - s' j) * (s j - s' j) :=
        Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, hpos⟩
      linarith
    have hsub : s i - s' i = 0 := mul_self_eq_zero.mp hi
    linarith
  · intro h
    rw [h]
    exact lossHS_self s'

/-- Symmetry of 1-qubit infidelity: `Δ_IF(s, s') = Δ_IF(s', s)` (Eq. (20)). -/
public theorem lossIF_symm (s s' : BlochVec) : lossIF s s' = lossIF s' s := by
  unfold lossIF
  rw [dot3_comm s s', mul_comm (Real.sqrt (1 - normSq3 s))]

/-- Zero-on-diagonal property of infidelity for valid Bloch vectors: `Δ_IF(s, s) = 0`
(Eq. (20)). -/
public theorem lossIF_self {s : BlochVec} (hs : normSq3 s ≤ 1) : lossIF s s = 0 := by
  unfold lossIF
  have h1 : 0 ≤ 1 - normSq3 s := by linarith
  have hsq : Real.sqrt (1 - normSq3 s) * Real.sqrt (1 - normSq3 s) = 1 - normSq3 s :=
    Real.mul_self_sqrt h1
  rw [hsq]
  change (1 / 2 : ℝ) * (1 - normSq3 s - (1 - normSq3 s)) = 0
  ring

/-- Nonnegativity of 1-qubit infidelity on the Bloch ball (`‖s‖² ≤ 1`, `‖s'‖² ≤ 1`)
(Eq. (20)): proved from the 4D Cauchy–Schwarz inequality on `(s, √(1 - ‖s‖²))`. -/
public theorem lossIF_nonneg {s s' : BlochVec} (hs : normSq3 s ≤ 1) (hs' : normSq3 s' ≤ 1) :
    0 ≤ lossIF s s' := by
  unfold lossIF
  have hcs : dot3 s s' ^ 2 ≤ normSq3 s * normSq3 s' := dot3_sq_le_normSq3_mul s s'
  have ha : 0 ≤ Real.sqrt (1 - normSq3 s) := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt (1 - normSq3 s') := Real.sqrt_nonneg _
  have hsq_a : Real.sqrt (1 - normSq3 s) ^ 2 = 1 - normSq3 s := Real.sq_sqrt (by linarith)
  have hsq_b : Real.sqrt (1 - normSq3 s') ^ 2 = 1 - normSq3 s' := Real.sq_sqrt (by linarith)
  have hns : 0 ≤ normSq3 s := normSq3_nonneg s
  have hns' : 0 ≤ normSq3 s' := normSq3_nonneg s'
  have hprod :
      (dot3 s s' + Real.sqrt (1 - normSq3 s) * Real.sqrt (1 - normSq3 s')) ^ 2 ≤ 1 := by
    have hdiff :
        (Real.sqrt (normSq3 s) * Real.sqrt (1 - normSq3 s') -
          Real.sqrt (normSq3 s') * Real.sqrt (1 - normSq3 s)) ^ 2 ≥ 0 := sq_nonneg _
    have hcross :
        2 * Real.sqrt (normSq3 s * normSq3 s') *
          (Real.sqrt (1 - normSq3 s) * Real.sqrt (1 - normSq3 s')) ≤
        normSq3 s * (1 - normSq3 s') + normSq3 s' * (1 - normSq3 s) := by
      have h1 : Real.sqrt (normSq3 s * normSq3 s') =
          Real.sqrt (normSq3 s) * Real.sqrt (normSq3 s') := Real.sqrt_mul hns _
      have hs1 : Real.sqrt (normSq3 s) ^ 2 = normSq3 s := Real.sq_sqrt hns
      have hs2 : Real.sqrt (normSq3 s') ^ 2 = normSq3 s' := Real.sq_sqrt hns'
      rw [h1]
      nlinarith [hdiff, hs1, hs2, hsq_a, hsq_b]
    have hdot_le : dot3 s s' ≤ Real.sqrt (normSq3 s * normSq3 s') := by
      calc dot3 s s' ≤ |dot3 s s'| := le_abs_self _
        _ = Real.sqrt (dot3 s s' ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (normSq3 s * normSq3 s') := Real.sqrt_le_sqrt hcs
    have hab : 0 ≤ Real.sqrt (1 - normSq3 s) * Real.sqrt (1 - normSq3 s') := mul_nonneg ha hb
    nlinarith [hcs, hsq_a, hsq_b, hcross, hdot_le, hab]
  have hle1 : dot3 s s' + Real.sqrt (1 - normSq3 s) * Real.sqrt (1 - normSq3 s') ≤ 1 := by
    nlinarith
  linarith

/-- Pure-state coincidence of the two 1-qubit loss functions (Eqs. (18) and (20)):
when `‖s‖² = ‖s'‖² = 1`, `Δ_IF(s, s') = Δ_HS(s, s') = (1 - s · s') / 2`. -/
public theorem lossIF_eq_lossHS_pure {s s' : BlochVec}
    (hs : normSq3 s = 1) (hs' : normSq3 s' = 1) :
    lossIF s s' = lossHS s s' := by
  unfold lossIF lossHS
  rw [hs, hs']
  simp only [sub_self, Real.sqrt_zero, mul_zero, sub_zero]
  have hexp : normSq3 (fun i => s i - s' i) = normSq3 s + normSq3 s' - 2 * dot3 s s' := by
    unfold normSq3 dot3
    simp only [Fin.sum_univ_three]
    ring
  rw [hexp, hs, hs']
  ring

/-- General comparison between Hilbert–Schmidt loss and infidelity on the Bloch ball
(Eqs. (18) and (20)): `Δ_HS(s, s') ≤ Δ_IF(s, s')` for all `‖s‖² ≤ 1`, `‖s'‖² ≤ 1`. -/
public theorem lossHS_le_lossIF {s s' : BlochVec} (hs : normSq3 s ≤ 1) (hs' : normSq3 s' ≤ 1) :
    lossHS s s' ≤ lossIF s s' := by
  unfold lossHS lossIF
  have hexp : normSq3 (fun i => s i - s' i) = normSq3 s + normSq3 s' - 2 * dot3 s s' := by
    unfold normSq3 dot3
    simp only [Fin.sum_univ_three]
    ring
  rw [hexp]
  have h1 : 0 ≤ 1 - normSq3 s := by linarith
  have h2 : 0 ≤ 1 - normSq3 s' := by linarith
  have hsq1 : Real.sqrt (1 - normSq3 s) ^ 2 = 1 - normSq3 s := Real.sq_sqrt h1
  have hsq2 : Real.sqrt (1 - normSq3 s') ^ 2 = 1 - normSq3 s' := Real.sq_sqrt h2
  have h_amgm : 2 * (Real.sqrt (1 - normSq3 s) * Real.sqrt (1 - normSq3 s')) ≤
      (1 - normSq3 s) + (1 - normSq3 s') := by
    nlinarith [sq_nonneg (Real.sqrt (1 - normSq3 s) - Real.sqrt (1 - normSq3 s')), hsq1, hsq2]
  linarith

/-! ## Single-measurement Fisher matrix and Sherman–Morrison A-optimality update
(Eqs. (11)–(15), Sec. III) -/

/-- Single-trial Fisher information matrix for projective measurement along unit axis `a`
at Bloch state `s` (`‖s‖ < 1`): `F(a, s) = (1 / (1 - (a · s)²)) a aᵀ` (Eq. (12)). -/
public noncomputable def singleFisher (a s : BlochVec) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (1 - dot3 a s ^ 2)) • Matrix.of fun i j => a i * a j

/-- Quadratic form of the single-trial Fisher matrix:
`vᵀ F(a, s) v = (a · v)² / (1 - (a · s)²)` (Eq. (12)). -/
public theorem singleFisher_quadForm (a s v : BlochVec) :
    ∑ i : Fin 3, ∑ j : Fin 3, v i * singleFisher a s i j * v j =
      dot3 a v ^ 2 / (1 - dot3 a s ^ 2) := by
  unfold singleFisher dot3
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Positive semidefiniteness of the single-trial Fisher matrix on the interior Bloch ball
(`‖a‖² = 1`, `‖s‖² < 1`): `vᵀ F(a, s) v ≥ 0` for all `v ∈ ℝ³` (Eq. (12)). -/
public theorem singleFisher_quadForm_nonneg {a s : BlochVec} (ha : normSq3 a = 1)
    (hs : normSq3 s < 1) (v : BlochVec) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, v i * singleFisher a s i j * v j := by
  rw [singleFisher_quadForm]
  have hden : 0 < 1 - dot3 a s ^ 2 := by
    have hsq := dot3_sq_le_of_unit_axis ha (s := s)
    linarith
  exact div_nonneg (sq_nonneg _) (le_of_lt hden)

/-- Trace of the single-trial Fisher matrix: for a unit measurement axis `‖a‖² = 1`,
`tr F(a, s) = 1 / (1 - (a · s)²) ≥ 1` (Eq. (12)). -/
public theorem singleFisher_trace {a s : BlochVec} (ha : normSq3 a = 1) :
    Matrix.trace (singleFisher a s) = 1 / (1 - dot3 a s ^ 2) := by
  unfold singleFisher Matrix.trace Matrix.diag
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  change 1 / (1 - dot3 a s ^ 2) * normSq3 a = 1 / (1 - dot3 a s ^ 2)
  rw [ha, mul_one]

/-- Radial amplification of the single-trial Fisher trace: for `‖a‖² = 1` and `‖s‖² < 1`,
`1 ≤ tr F(a, s) ≤ 1 / (1 - ‖s‖²)`, with equality at `a ⊥ s` (lower) and `a ∥ s` (upper)
(Eq. (12)). -/
public theorem singleFisher_trace_bounds {a s : BlochVec} (ha : normSq3 a = 1)
    (hs : normSq3 s < 1) :
    1 ≤ Matrix.trace (singleFisher a s) ∧
      Matrix.trace (singleFisher a s) ≤ 1 / (1 - normSq3 s) := by
  rw [singleFisher_trace ha]
  have hsq : dot3 a s ^ 2 ≤ normSq3 s := dot3_sq_le_of_unit_axis ha
  have hden1 : 0 < 1 - dot3 a s ^ 2 := by linarith
  have hden2 : 0 < 1 - normSq3 s := by linarith
  constructor
  · rw [le_div_iff₀ hden1]
    nlinarith [sq_nonneg (dot3 a s)]
  · rw [div_le_div_iff₀ hden1 hden2]
    linarith

/-- Rank-1 matrix `a aᵀ` in `Matrix (Fin n) (Fin n) ℝ`. -/
public def rankOneMat {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => a i * a j

/-- Sherman–Morrison rank-1 update identity (algebraic core of the analytic A-optimality
criterion, Eqs. (14)–(15) & Sec. III): if `F * Finv = 1` and `1 + c * (aᵀ Finv a) ≠ 0`, then
`Finv - (c / (1 + c * (aᵀ Finv a))) • (Finv * (a aᵀ) * Finv)` is the right inverse of
`F + c • (a aᵀ)`. -/
public theorem sherman_morrison_right_inv {n : ℕ} (F Finv : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (c : ℝ) (hinv : F * Finv = 1)
    (hden : 1 + c * (∑ i, ∑ j, a i * Finv i j * a j) ≠ 0) :
    (F + c • rankOneMat a) *
      (Finv - (c / (1 + c * (∑ i, ∑ j, a i * Finv i j * a j))) •
        (Finv * rankOneMat a * Finv)) = 1 := by
  set alpha : ℝ := ∑ i, ∑ j, a i * Finv i j * a j with halpha
  set denom : ℝ := 1 + c * alpha with hdenom
  have hrank : rankOneMat a * (Finv * rankOneMat a) = alpha • rankOneMat a := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply, smul_eq_mul]
    have hinner : ∀ k, (∑ l, Finv k l * (a l * a j)) = (∑ l, Finv k l * a l) * a j := by
      intro k
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hinner]
    calc ∑ k, a i * a k * ((∑ l, Finv k l * a l) * a j)
        = (∑ k, a k * (∑ l, Finv k l * a l)) * (a i * a j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = alpha * (a i * a j) := by
          congr 1
          rw [halpha]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
  have h1 : F * (Finv * rankOneMat a * Finv) = rankOneMat a * Finv := by
    calc F * (Finv * rankOneMat a * Finv)
        = (F * Finv) * rankOneMat a * Finv := by simp only [Matrix.mul_assoc]
      _ = rankOneMat a * Finv := by rw [hinv, Matrix.one_mul]
  have h2 : rankOneMat a * (Finv * rankOneMat a * Finv) = alpha • (rankOneMat a * Finv) := by
    calc rankOneMat a * (Finv * rankOneMat a * Finv)
        = (rankOneMat a * (Finv * rankOneMat a)) * Finv := by simp only [Matrix.mul_assoc]
      _ = (alpha • rankOneMat a) * Finv := by rw [hrank]
      _ = alpha • (rankOneMat a * Finv) := Matrix.smul_mul _ _ _
  have hcoeff : c - c / denom - c * (c / denom * alpha) = 0 := by
    have hdenom_ne : denom ≠ 0 := hden
    field_simp
    rw [hdenom]
    ring
  calc (F + c • rankOneMat a) * (Finv - (c / denom) • (Finv * rankOneMat a * Finv))
      = (F + c • rankOneMat a) * Finv -
          (c / denom) • ((F + c • rankOneMat a) * (Finv * rankOneMat a * Finv)) := by
        rw [Matrix.mul_sub, Matrix.mul_smul]
    _ = (F * Finv + c • (rankOneMat a * Finv)) -
          (c / denom) • (F * (Finv * rankOneMat a * Finv) +
            c • (rankOneMat a * (Finv * rankOneMat a * Finv))) := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    _ = 1 + (c - c / denom - c * (c / denom * alpha)) • (rankOneMat a * Finv) := by
        rw [hinv, h1, h2]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

/-- Trace reduction formula for the A-optimality objective `K̃_{n+1} = tr[H F̃_{n+1}⁻¹]`
(Eqs. (14)–(15)): updating `F̃_n` by a rank-1 Fisher term `c a aᵀ` decreases the trace
objective by exactly `c · tr[H F̃_n⁻¹ (a aᵀ) F̃_n⁻¹] / (1 + c · aᵀ F̃_n⁻¹ a)`. -/
public theorem aOptimality_trace_reduction {n : ℕ}
    (H Finv : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (c alpha : ℝ) :
    Matrix.trace (H * (Finv - (c / (1 + c * alpha)) • (Finv * rankOneMat a * Finv))) =
      Matrix.trace (H * Finv) -
        (c / (1 + c * alpha)) * Matrix.trace (H * (Finv * rankOneMat a * Finv)) := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

/-- A-optimality selection criterion equivalence (Eq. (15)): minimizing the updated objective
`K₀ - gain(a)` over candidate axes `a` is equivalent to maximizing the nonnegative gain
`gain(a)`. -/
public theorem aOptimality_min_iff_max_gain {K0 g1 g2 : ℝ} :
    K0 - g1 ≤ K0 - g2 ↔ g2 ≤ g1 := by
  constructor <;> intro h <;> linarith

/-! ## Two-step adaptive budget split and asymptotic scaling (Eq. (21) & Sec. I) -/

/-- Two-step adaptive copy allocation: total trials `N = N₁ + N₂` (Eq. (21)). -/
public def twoStepTotal (N1 N2 : ℕ) : ℕ := N1 + N2

/-- Asymptotic scaling comparison (Sec. I & II.D): for every `N ≥ 1`, adaptive `N⁻¹` scaling
dominates nonadaptive `N⁻³/⁴` scaling, recorded algebraically as `N⁻¹ ≤ N⁻³/⁴` via
`(1/N)^4 ≤ (1/N)^3`. -/
public theorem adaptive_beats_nonadaptive_scaling {N : ℝ} (hN : 1 ≤ N) :
    (1 / N) ^ 4 ≤ (1 / N) ^ 3 := by
  have hpos : 0 < N := by linarith
  have hle1 : 1 / N ≤ 1 := by
    rw [div_le_one hpos]
    exact hN
  have hnn : 0 ≤ (1 / N) ^ 3 := by positivity
  calc (1 / N) ^ 4 = (1 / N) ^ 3 * (1 / N) := by ring
    _ ≤ (1 / N) ^ 3 * 1 := mul_le_mul_of_nonneg_left hle1 hnn
    _ = (1 / N) ^ 3 := mul_one _

end QatlibQuantumMeasurement.Papers.AdaptQubit12

end
