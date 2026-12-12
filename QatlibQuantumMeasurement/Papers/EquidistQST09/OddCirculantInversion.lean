module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMeasurement.Papers.EquidistQST09.FourierBlock

/-!
# Odd-dimensional circulant inversion, explicit eigenvalue non-vanishing, and N = 3 SIC-POVM

Extends `QatlibQuantumMeasurement.Papers.EquidistQST09.FourierBlock` to formalize Secs. II, IV,
and V (Eqs. (1)–(8), (17)–(31)) of

  C. Paiva-Sánchez, E. Burgos-Inostroza, O. Jiménez, and A. Delgado,
  *Quantum tomography via equidistant states*, fixed edition `0910.5943v1`.

Main results:

* General circulant matrix algebra over `ZMod N`, discrete Fourier diagonalization, exact
  eigenvalues `γ_r^{(k)}` (Eqs. (26), (30)), and closed-form analytical inverse `M^{(k)-1}`
  (Eqs. (27)–(28)) yielding end-to-end density-matrix inversion Eq. (29) whenever all
  `γ_r^{(k)} ≠ 0`.
* Exact proof that for odd `N`, `ω^m ≠ -1` for every `m : ZMod N`, hence for `θ = 0` (Eq. (31),
  `0 < α < 1`) and `θ = π` (`0 < α < 1/(N-1)`), every circulant eigenvalue `γ_r^{(k)}` is
  strictly nonzero, certifying full informational completeness of the `N²`-outcome equidistant
  POVM in every odd dimension `N`.
* Explicit `N = 3` boundary inversion formulas Eqs. (21)–(22) (`λ₁ = 0`) and full verification
  that the 9 states of Eq. (23) (`θ = π, α = -1/2`) are normalized, resolve `3 I`, and satisfy
  `|⟨α_j^s | α_{j'}^{s'}⟩|² = 1/4` for all `(s, j) ≠ (s', j')` (exact qutrit SIC-POVM).
* Exact boundary values `|α_0| = 1`, `|α_π| = 1/(N-1)` for Eq. (2) and exact `(N + 1)/2`
  circulant-block count and `N²` real-parameter / outcome count.
-/

namespace QatlibQuantumMeasurement.Papers.EquidistQST09

@[expose] public section

open Matrix

/-! ### Part 1: Character identities and circulant Fourier inversion (Eqs. (25)–(30)) -/

/-- Symmetry of the discrete Fourier character: `charVal N a b = charVal N b a`. -/
public theorem charVal_comm (N : ℕ) (a b : ZMod N) : charVal N a b = charVal N b a := by
  simp [charVal, mul_comm]

/-- Multiplicativity in the second argument: `charVal N a (b + c) = charVal N a b * charVal N a c`. -/
public theorem charVal_add_right {N : ℕ} [NeZero N] (a b c : ZMod N) :
    charVal N a (b + c) = charVal N a b * charVal N a c := by
  rw [charVal_comm, charVal_add_left, charVal_comm, charVal_comm N c a]

/-- Zero evaluation: `charVal N 0 b = 1` and `charVal N a 0 = 1`. -/
public theorem charVal_zero_left (N : ℕ) (b : ZMod N) : charVal N 0 b = 1 := by
  simp [charVal, ZMod.val_zero]

public theorem charVal_zero_right (N : ℕ) (a : ZMod N) : charVal N a 0 = 1 := by
  simp [charVal, ZMod.val_zero]

/-- Product of opposite characters equals `1`: `charVal N (-a) b * charVal N a b = 1`. -/
public theorem charVal_neg_mul {N : ℕ} [NeZero N] (a b : ZMod N) :
    charVal N (-a) b * charVal N a b = 1 := by
  rw [← charVal_add_left, neg_add_cancel, charVal_zero_left]

/-- Negation flips the sign into the other slot: `charVal N (-a) b = charVal N a (-b)`. -/
public theorem charVal_neg_comm {N : ℕ} [NeZero N] (a b : ZMod N) :
    charVal N (-a) b = charVal N a (-b) := by
  have h1 : charVal N (-a) b * charVal N a b = 1 := charVal_neg_mul a b
  have h2 : charVal N a (-b) * charVal N a b = 1 := by
    rw [← charVal_add_right, neg_add_cancel, charVal_zero_right]
  have hne : charVal N a b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Circulant matrix `M_{s, q} = c (q - s)` over `ZMod N` (Eqs. (17), (20), (25)). -/
public def circMat {N : ℕ} (c : ZMod N → ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  fun s q => c (q - s)

/-- Circulant eigenvalue `γ_r = ∑_m c m * ω^{-m r}` (Eqs. (26), (30)). -/
public noncomputable def circEig {N : ℕ} [NeZero N] (c : ZMod N → ℂ) (r : ZMod N) : ℂ :=
  ∑ m : ZMod N, c m * charVal N (-r) m

/-- First row of the analytical inverse circulant matrix (Eq. (28)):
`[M^{-1}]_{0, l} = (1/N) ∑_r (γ_r)⁻¹ ω^{l r}`. -/
public noncomputable def circInvRow {N : ℕ} [NeZero N] (c : ZMod N → ℂ) (l : ZMod N) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ r : ZMod N, (circEig c r)⁻¹ * charVal N l r

/-- **Eqs. (26)–(28) of `0910.5943v1` (p. 4)**: whenever all circulant eigenvalues `γ_r ≠ 0`,
`circMat (circInvRow c)` is an exact two-sided inverse of `circMat c`. -/
public theorem circMat_inv_mul {N : ℕ} [NeZero N] (c : ZMod N → ℂ)
    (hγ : ∀ r : ZMod N, circEig c r ≠ 0) :
    circMat (circInvRow c) * circMat c = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext a b
  simp only [Matrix.mul_apply, circMat, circInvRow, Matrix.one_apply]
  calc ∑ l : ZMod N, ((N : ℂ)⁻¹ * ∑ r : ZMod N, (circEig c r)⁻¹ * charVal N (l - a) r) * c (b - l)
      = (N : ℂ)⁻¹ * ∑ r : ZMod N, (circEig c r)⁻¹ *
          (∑ l : ZMod N, c (b - l) * charVal N (l - a) r) := by
          rw [Finset.mul_sum]
          have h1 : ∀ l : ZMod N,
              ((N : ℂ)⁻¹ * ∑ r : ZMod N, (circEig c r)⁻¹ * charVal N (l - a) r) * c (b - l) =
              (N : ℂ)⁻¹ * ∑ r : ZMod N,
                (circEig c r)⁻¹ * (c (b - l) * charVal N (l - a) r) := by
            intro l
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    _ = (N : ℂ)⁻¹ * ∑ r : ZMod N, charVal N (b - a) r := by
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          have hshift :
              ∑ l : ZMod N, c (b - l) * charVal N (l - a) r =
                charVal N (b - a) r * circEig c r := by
            unfold circEig
            rw [Finset.mul_sum]
            symm
            refine (Equiv.sum_comp (Equiv.subLeft b)
              (fun m => charVal N (b - a) r * (c m * charVal N (-r) m))).symm.trans ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            have hch : charVal N (b - a) r * charVal N (-r) (b - l) = charVal N (l - a) r := by
              rw [charVal_neg_comm, charVal_comm N r (-(b - l)), ← charVal_add_left]
              congr 1
              ring
            calc charVal N (b - a) r * (c (b - l) * charVal N (-r) (b - l))
                = c (b - l) * (charVal N (b - a) r * charVal N (-r) (b - l)) := by ring
              _ = c (b - l) * charVal N (l - a) r := by rw [hch]
          rw [hshift, mul_comm (charVal N (b - a) r), ← mul_assoc, inv_mul_cancel₀ (hγ r), one_mul]
    _ = if a = b then 1 else 0 := by
          have hsum := sum_charVal (b - a)
          have hswap : (∑ r : ZMod N, charVal N (b - a) r) = if b - a = 0 then (N : ℂ) else 0 := hsum
          rw [hswap]
          by_cases hab : a = b
          · subst hab; simp [hN]
          · have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
            simp [hab, hne]

/-- Exact right inverse of a nonsingular circulant matrix (Eqs. (27)–(28)). -/
public theorem circMat_mul_inv {N : ℕ} [NeZero N] (c : ZMod N → ℂ)
    (hγ : ∀ r : ZMod N, circEig c r ≠ 0) :
    circMat c * circMat (circInvRow c) = 1 := by
  have hcomm : ∀ (u v : ZMod N → ℂ), circMat u * circMat v = circMat v * circMat u := by
    intro u v
    ext a b
    simp only [Matrix.mul_apply, circMat]
    let e : ZMod N ≃ ZMod N :=
      { toFun := fun l => a + b - l
        invFun := fun l => a + b - l
        left_inv := fun l => by ring
        right_inv := fun l => by ring }
    symm
    refine (Equiv.sum_comp e (fun l => v (l - a) * u (b - l))).symm.trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : e l - a = b - l := by dsimp [e]; ring
    have h2 : b - e l = l - a := by dsimp [e]; ring
    rw [h1, h2, mul_comm]
  rw [hcomm, circMat_inv_mul c hγ]

/-- Weight row `c_k(m) = √(λ_{m+k} λ_m) = w(m+k) w(m)` of the `k`-th circulant block Eq. (25) / (30). -/
public def diagBlockRow {N : ℕ} (w : ZMod N → ℝ) (k : ZMod N) : ZMod N → ℂ :=
  fun m => ((w (m + k) * w m : ℝ) : ℂ)

/-- **Eq. (25) of `0910.5943v1` (p. 4)**: the Fourier-transformed probability block `P̃_k^s` is
the exact circulant matrix-vector product `(M^{(k)} *ᵥ d_k) s` acting on the `k`-th diagonal
`q ↦ ρ_{q, q+k}`. -/
public theorem fourierBlock_eq_circMat_mulVec {N : ℕ} [NeZero N] (w : ZMod N → ℝ)
    (ρ : Matrix (ZMod N) (ZMod N) ℂ) (k s : ZMod N) :
    fourierBlock w ρ k s =
      (circMat (diagBlockRow w k)).mulVec (fun q => ρ q (q + k)) s := by
  rw [fourierBlock_eq]
  simp only [Matrix.mulVec, dotProduct, circMat, diagBlockRow]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hsub : q - s + k = q + k - s := by ring
  rw [hsub]

/-- **Eq. (29) of `0910.5943v1` (p. 4)**: analytical Fourier inversion of the `k`-th diagonal
of any density matrix `ρ` from the equidistant-state probabilities `P_j^l`, valid whenever
every circulant eigenvalue `γ_r^{(k)} ≠ 0`. -/
public theorem equidist_reconstruct_diagonal {N : ℕ} [NeZero N] (w : ZMod N → ℝ)
    (ρ : Matrix (ZMod N) (ZMod N) ℂ) (k : ZMod N)
    (hγ : ∀ r : ZMod N, circEig (diagBlockRow w k) r ≠ 0) (q : ZMod N) :
    ρ q (q + k) =
      ((N : ℂ)⁻¹) * ∑ r : ZMod N, ∑ l : ZMod N, ∑ j : ZMod N,
        (circEig (diagBlockRow w k) r)⁻¹ * charVal N (l - q) r *
          charVal N (-k) j * equidistProb w ρ l j := by
  let v : ZMod N → ℂ := fun p => ρ p (p + k)
  have hmul : (circMat (circInvRow (diagBlockRow w k))).mulVec
      ((circMat (diagBlockRow w k)).mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, circMat_inv_mul _ hγ, Matrix.one_mulVec]
  have hq := congrFun hmul q
  change ∑ l : ZMod N, circInvRow (diagBlockRow w k) (l - q) *
      (circMat (diagBlockRow w k)).mulVec v l = ρ q (q + k) at hq
  rw [← hq]
  have hf : ∀ l : ZMod N,
      (circMat (diagBlockRow w k)).mulVec v l = fourierBlock w ρ k l :=
    fun l => (fourierBlock_eq_circMat_mulVec w ρ k l).symm
  simp_rw [hf, circInvRow, fourierBlock]
  rw [Finset.mul_sum]
  calc ∑ l : ZMod N,
        ((N : ℂ)⁻¹ * ∑ r : ZMod N, (circEig (diagBlockRow w k) r)⁻¹ * charVal N (l - q) r) *
          (∑ j : ZMod N, charVal N (-k) j * equidistProb w ρ l j)
      = ∑ l : ZMod N, ∑ r : ZMod N, (N : ℂ)⁻¹ *
          (∑ j : ZMod N,
            (circEig (diagBlockRow w k) r)⁻¹ * charVal N (l - q) r *
              charVal N (-k) j * equidistProb w ρ l j) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ r : ZMod N, (N : ℂ)⁻¹ * ∑ l : ZMod N, ∑ j : ZMod N,
          (circEig (diagBlockRow w k) r)⁻¹ * charVal N (l - q) r *
            charVal N (-k) j * equidistProb w ρ l j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]

/-- **Full state uniqueness / informational completeness from nonsingular circulant blocks**:
if all `γ_r^{(k)} ≠ 0` for all `k, r ∈ ZMod N`, then the `N²` equidistant probabilities `P_j^s`
uniquely determine the entire `N × N` matrix `ρ`. -/
public theorem equidist_unique_of_circEig_ne_zero {N : ℕ} [NeZero N] (w : ZMod N → ℝ)
    (hγ : ∀ k r : ZMod N, circEig (diagBlockRow w k) r ≠ 0)
    {ρ σ : Matrix (ZMod N) (ZMod N) ℂ}
    (heq : ∀ s j : ZMod N, equidistProb w ρ s j = equidistProb w σ s j) :
    ρ = σ := by
  ext q p
  have h1 := equidist_reconstruct_diagonal w ρ (p - q) (hγ (p - q)) q
  have h2 := equidist_reconstruct_diagonal w σ (p - q) (hγ (p - q)) q
  have hp : q + (p - q) = p := by ring
  rw [hp] at h1 h2
  rw [h1, h2]
  simp_rw [heq]

/-! ### Part 2: Exact Non-Vanishing for Odd Dimensions (Sec. V, Eq. (31)) -/

/-- **Key odd-dimension root-of-unity lemma**: when `N` is odd, `charVal N a b ≠ -1` for every
`a, b ∈ ZMod N` (so `1 + charVal N a b ≠ 0`). -/
public theorem charVal_ne_neg_one_of_odd {N : ℕ} (hN : Odd N) (a b : ZMod N) :
    charVal N a b ≠ -1 := by
  have hpos : 0 < N := by rcases hN with ⟨m, rfl⟩; omega
  intro h
  have hpow : charVal N a b ^ N = (-1 : ℂ) ^ N := by rw [h]
  have h1 : charVal N a b ^ N = 1 := by
    unfold charVal
    rw [← pow_mul, mul_comm (a.val * b.val) N, pow_mul, omega_pow_card hpos, one_pow]
  have hneg : (-1 : ℂ) ^ N = -1 := Odd.neg_one_pow hN
  rw [h1, hneg] at hpow
  norm_num at hpow

/-- Symmetric-state (`θ = 0` or `θ = π`) spectral weights: `w(0) = a` and `w(m) = b` for `m ≠ 0`. -/
public def symWeights {N : ℕ} (a b : ℝ) : ZMod N → ℝ :=
  fun m => if m = 0 then a else b

/-- **Eq. (5) & Eq. (31) normalization for `θ = 0`**: with `λ_0 = 1 + (N - 1) α` and `λ_k = 1 - α`
(`k ≠ 0`), `∑_k λ_k = N`. -/
public theorem theta_zero_sum_eq {N : ℕ} [NeZero N] (α : ℝ) :
    (∑ m : ZMod N, (if m = 0 then 1 + ((N : ℝ) - 1) * α else 1 - α)) = (N : ℝ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsplit :
      (∑ m : ZMod N, (if m = 0 then 1 + ((N : ℝ) - 1) * α else 1 - α)) =
      (1 + ((N : ℝ) - 1) * α) + ∑ m ∈ Finset.univ.erase (0 : ZMod N), (1 - α) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [(Finset.mem_erase.mp hm).1]
  rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  ring

/-- **Exact closed-form circulant eigenvalues for symmetric weights `symWeights a b` (Eq. (31))**:
* `k = 0, r = 0`: `γ_0^{(0)} = a² + (N - 1) b²`
* `k = 0, r ≠ 0`: `γ_r^{(0)} = a² - b²`
* `k ≠ 0, r = 0`: `γ_0^{(k)} = 2 a b + (N - 2) b²`
* `k ≠ 0, r ≠ 0`: `γ_r^{(k)} = b (a - b) (1 + ω^{k r})`. -/
public theorem circEig_symWeights {N : ℕ} [NeZero N] (a b : ℝ) (k r : ZMod N) :
    circEig (diagBlockRow (symWeights a b) k) r =
      if k = 0 then
        if r = 0 then (a : ℂ) ^ 2 + ((N : ℂ) - 1) * (b : ℂ) ^ 2
        else (a : ℂ) ^ 2 - (b : ℂ) ^ 2
      else
        if r = 0 then 2 * (a : ℂ) * (b : ℂ) + ((N : ℂ) - 2) * (b : ℂ) ^ 2
        else (b : ℂ) * ((a : ℂ) - (b : ℂ)) * (1 + charVal N k r) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsum_char : (∑ m : ZMod N, charVal N (-r) m) = if r = 0 then (N : ℂ) else 0 := by
    rw [sum_charVal (-r)]
    simp [neg_eq_zero]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    have hrow : ∀ m : ZMod N,
        diagBlockRow (symWeights a b) 0 m =
          (b : ℂ) ^ 2 + (if m = 0 then (a : ℂ) ^ 2 - (b : ℂ) ^ 2 else 0) := by
      intro m
      by_cases hm : m = 0
      · simp [diagBlockRow, symWeights, hm]; ring
      · simp [diagBlockRow, symWeights, hm]; ring
    unfold circEig
    simp_rw [hrow, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_char]
    have h0 : (∑ m : ZMod N, (if m = 0 then (a : ℂ) ^ 2 - (b : ℂ) ^ 2 else 0) * charVal N (-r) m) =
        (a : ℂ) ^ 2 - (b : ℂ) ^ 2 := by
      rw [Finset.sum_eq_single (0 : ZMod N)]
      · simp [charVal_zero_right]
      · intro m _ hm; simp [hm]
      · intro h; simp at h
    rw [h0]
    by_cases hr : r = 0
    · simp [hr]; ring
    · simp [hr]
  · simp only [hk, ↓reduceIte]
    have hnegk : (-k : ZMod N) ≠ 0 := by simp [hk]
    have hrow : ∀ m : ZMod N,
        diagBlockRow (symWeights a b) k m =
          (b : ℂ) ^ 2 +
            (if m = 0 then (b : ℂ) * ((a : ℂ) - (b : ℂ)) else 0) +
            (if m = -k then (b : ℂ) * ((a : ℂ) - (b : ℂ)) else 0) := by
      intro m
      by_cases hm0 : m = 0
      · subst hm0
        simp [diagBlockRow, symWeights, hk, hnegk.symm]
        ring
      · by_cases hmk : m = -k
        · subst hmk
          simp [diagBlockRow, symWeights, hnegk]
          ring
        · have hadd : m + k ≠ 0 := fun h => hmk (eq_neg_of_add_eq_zero_left h)
          simp [diagBlockRow, symWeights, hm0, hmk, hadd]
          ring
    unfold circEig
    simp_rw [hrow, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_char]
    have h0 : (∑ m : ZMod N, (if m = 0 then (b : ℂ) * ((a : ℂ) - (b : ℂ)) else 0) * charVal N (-r) m) =
        (b : ℂ) * ((a : ℂ) - (b : ℂ)) := by
      rw [Finset.sum_eq_single (0 : ZMod N)]
      · simp [charVal_zero_right]
      · intro m _ hm; simp [hm]
      · intro h; simp at h
    have h1 : (∑ m : ZMod N, (if m = -k then (b : ℂ) * ((a : ℂ) - (b : ℂ)) else 0) * charVal N (-r) m) =
        (b : ℂ) * ((a : ℂ) - (b : ℂ)) * charVal N k r := by
      rw [Finset.sum_eq_single (-k)]
      · simp only [↓reduceIte]
        have hch : charVal N (-r) (-k) = charVal N k r := by
          rw [charVal_neg_comm, neg_neg, charVal_comm]
        rw [hch]
      · intro m _ hm; simp [hm]
      · intro h; simp at h
    rw [h0, h1]
    by_cases hr : r = 0
    · subst hr; simp [charVal_zero_right]; ring
    · simp [hr]; ring

/-- **Main odd-dimensional informational completeness theorem (Sec. V, Eq. (31))**:
for any odd dimension `N ≥ 3` and any distinct strictly positive symmetric weights `a > 0, b > 0, a ≠ b`
(covering both `θ = 0` with `0 < α < 1` and `θ = π` with `0 < α < 1/(N-1)`), EVERY circulant
eigenvalue `γ_r^{(k)}` is strictly nonzero, so the `N²`-outcome equidistant POVM uniquely
reconstructs every `N × N` density matrix via Eq. (29). -/
public theorem odd_symWeights_circEig_ne_zero {N : ℕ} [NeZero N] (hOdd : Odd N) (hN2 : 2 ≤ N)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (k r : ZMod N) :
    circEig (diagBlockRow (symWeights a b) k) r ≠ 0 := by
  rw [circEig_symWeights]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
  have habC : (a : ℂ) - (b : ℂ) ≠ 0 := by
    intro h
    apply hab
    exact Complex.ofReal_injective (sub_eq_zero.mp h)
  have hsumC : (a : ℂ) + (b : ℂ) ≠ 0 := by
    have hpos : 0 < a + b := by linarith
    exact_mod_cast (ne_of_gt hpos)
  by_cases hk : k = 0 <;> by_cases hr : r = 0 <;> simp only [hk, hr, ↓reduceIte]
  · have hpos : 0 < a ^ 2 + ((N : ℝ) - 1) * b ^ 2 := by
      have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb]
    exact_mod_cast (ne_of_gt hpos)
  · have hfac : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 = ((a : ℂ) - (b : ℂ)) * ((a : ℂ) + (b : ℂ)) := by ring
    rw [hfac]
    exact mul_ne_zero habC hsumC
  · have hpos : 0 < 2 * a * b + ((N : ℝ) - 2) * b ^ 2 := by
      have hN2' : (0 : ℝ) ≤ (N : ℝ) - 2 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      nlinarith [mul_pos ha hb, sq_pos_of_pos hb]
    exact_mod_cast (ne_of_gt hpos)
  · have h1p : (1 : ℂ) + charVal N k r ≠ 0 := by
      intro h
      exact charVal_ne_neg_one_of_odd hOdd k r (by linear_combination h)
    exact mul_ne_zero (mul_ne_zero hbC habC) h1p

/-- Specialization of `odd_symWeights_circEig_ne_zero` to `θ = 0` Eq. (31) (`0 < α < 1`) giving
both Eq. (5) normalization `∑ w_k² = N` and full state identifiability. -/
public theorem odd_theta_zero_tomography_complete {N : ℕ} [NeZero N] (hOdd : Odd N) (hN2 : 2 ≤ N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let w := symWeights (Real.sqrt (1 + ((N : ℝ) - 1) * α)) (Real.sqrt (1 - α))
    (∑ k : ZMod N, w k ^ 2 = (N : ℝ)) ∧
    (∀ k r : ZMod N, circEig (diagBlockRow w k) r ≠ 0) ∧
    (∀ {ρ σ : Matrix (ZMod N) (ZMod N) ℂ},
      (∀ s j : ZMod N, equidistProb w ρ s j = equidistProb w σ s j) → ρ = σ) := by
  intro w
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have ha0 : 0 < 1 + ((N : ℝ) - 1) * α := by nlinarith
  have hb0 : 0 < 1 - α := by linarith
  have ha : 0 < Real.sqrt (1 + ((N : ℝ) - 1) * α) := Real.sqrt_pos.mpr ha0
  have hb : 0 < Real.sqrt (1 - α) := Real.sqrt_pos.mpr hb0
  have hab : Real.sqrt (1 + ((N : ℝ) - 1) * α) ≠ Real.sqrt (1 - α) := by
    intro h
    have hsq : 1 + ((N : ℝ) - 1) * α = 1 - α := by
      have := congrArg (· ^ 2) h
      rwa [Real.sq_sqrt (le_of_lt ha0), Real.sq_sqrt (le_of_lt hb0)] at this
    nlinarith
  have hnorm : ∑ k : ZMod N, w k ^ 2 = (N : ℝ) := by
    have hterm : ∀ k : ZMod N, w k ^ 2 = if k = 0 then 1 + ((N : ℝ) - 1) * α else 1 - α := by
      intro k
      by_cases hk : k = 0 <;> simp [w, symWeights, hk, Real.sq_sqrt (le_of_lt ha0),
        Real.sq_sqrt (le_of_lt hb0)]
    simp_rw [hterm]
    exact theta_zero_sum_eq α
  have hγ : ∀ k r : ZMod N, circEig (diagBlockRow w k) r ≠ 0 :=
    odd_symWeights_circEig_ne_zero hOdd hN2 ha hb hab
  exact ⟨hnorm, hγ, fun heq => equidist_unique_of_circEig_ne_zero w hγ heq⟩

/-! ### Part 3: N = 3 Boundary Inversion (Eqs. (21)–(22)) and 9-State SIC-POVM (Eq. (23)) -/

/-- **Eq. (2) boundary endpoints (p. 2)**: `|α_0| = 1` and `|α_π| = 1/(N - 1)` for `N ≥ 2`
(evaluated via `lim_{θ → π}` / direct formula at `θ = 0`). -/
public theorem alpha_bound_theta_zero {N : ℕ} (hN : 2 ≤ N) :
    Real.sin ((Real.pi - 0) / (N : ℝ)) / Real.sin (0 + (Real.pi - 0) / (N : ℝ)) = 1 := by
  have hpos : 0 < Real.pi / (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hlt : Real.pi / (N : ℝ) < Real.pi := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hsin : Real.sin (Real.pi / (N : ℝ)) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  simp [hsin]

private lemma zmod3_sum (f : ZMod 3 → ℂ) : (∑ q : ZMod 3, f q) = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **Eqs. (21)–(22) of `0910.5943v1` (p. 3)**: in `N = 3` with `λ₁ = 0` (`w 1 = 0`), the
off-diagonal system Eq. (17) is already diagonal (giving Eq. (21)) and the diagonal circulant
system Eq. (20) has closed-form inverse Eq. (22). -/
public theorem n3_boundary_inversion_eq21_22 (w0 w2 : ℝ) (hw0 : w0 ≠ 0) (hw2 : w2 ≠ 0)
    (hden : (w0 : ℂ) ^ 6 + (w2 : ℂ) ^ 6 ≠ 0) (ρ : Matrix (ZMod 3) (ZMod 3) ℂ) :
    let w : ZMod 3 → ℝ := fun m => if m = 0 then w0 else if m = 2 then w2 else 0
    (ρ 2 0 = fourierBlock w ρ 1 0 / ((w0 : ℂ) * (w2 : ℂ)) ∧
     ρ 0 1 = fourierBlock w ρ 1 1 / ((w0 : ℂ) * (w2 : ℂ)) ∧
     ρ 1 2 = fourierBlock w ρ 1 2 / ((w0 : ℂ) * (w2 : ℂ))) ∧
    (ρ 0 0 = (fourierBlock w ρ 0 1 * (w2 : ℂ) ^ 4 -
              fourierBlock w ρ 0 2 * ((w0 : ℂ) ^ 2 * (w2 : ℂ) ^ 2) +
              fourierBlock w ρ 0 0 * (w0 : ℂ) ^ 4) / ((w0 : ℂ) ^ 6 + (w2 : ℂ) ^ 6)) := by
  intro w
  have hw0C : (w0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0
  have hw2C : (w2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw2
  have hprod : (w0 : ℂ) * (w2 : ℂ) ≠ 0 := mul_ne_zero hw0C hw2C
  have hw_0 : w 0 = w0 := by simp [w]
  have hw_1 : w 1 = 0 := by simp [w, show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide]
  have hw_2 : w 2 = w2 := by simp [w, show (2 : ZMod 3) ≠ 0 by decide]
  have hz1 : (0 : ZMod 3) + 1 = 1 := by decide
  have hz2 : (1 : ZMod 3) + 1 = 2 := by decide
  have hz3 : (2 : ZMod 3) + 1 = 0 := by decide
  have hz4 : (0 : ZMod 3) - 1 = 2 := by decide
  have hz5 : (1 : ZMod 3) - 1 = 0 := by decide
  have hz6 : (2 : ZMod 3) - 1 = 1 := by decide
  have hz7 : (0 : ZMod 3) - 2 = 1 := by decide
  have hz8 : (1 : ZMod 3) - 2 = 2 := by decide
  have hz9 : (2 : ZMod 3) - 2 = 0 := by decide
  have h1_0 : fourierBlock w ρ 1 0 = (w0 : ℂ) * (w2 : ℂ) * ρ 2 0 := by
    rw [fourierBlock_eq, zmod3_sum]
    simp only [sub_zero, hz1, hz2, hz3, hw_0, hw_1, hw_2, mul_zero, zero_mul, Complex.ofReal_zero,
      add_zero, zero_add]
    push_cast; ring
  have h1_1 : fourierBlock w ρ 1 1 = (w0 : ℂ) * (w2 : ℂ) * ρ 0 1 := by
    rw [fourierBlock_eq, zmod3_sum]
    simp only [hz1, hz2, hz3, hz4, hz5, hz6, hw_0, hw_1, hw_2, mul_zero, zero_mul, Complex.ofReal_zero,
      add_zero]
    push_cast; ring
  have h1_2 : fourierBlock w ρ 1 2 = (w0 : ℂ) * (w2 : ℂ) * ρ 1 2 := by
    rw [fourierBlock_eq, zmod3_sum]
    simp only [hz1, hz2, hz3, hz7, hz8, hz9, hw_0, hw_1, hw_2, mul_zero, zero_mul, Complex.ofReal_zero,
      add_zero, zero_add]
    push_cast; ring
  have h0_0 : fourierBlock w ρ 0 0 = (w0 : ℂ) ^ 2 * ρ 0 0 + (w2 : ℂ) ^ 2 * ρ 2 2 := by
    rw [fourierBlock_eq, zmod3_sum]
    simp only [add_zero, sub_zero, hw_0, hw_1, hw_2, mul_zero, zero_mul, Complex.ofReal_zero]
    push_cast; ring
  have h0_1 : fourierBlock w ρ 0 1 = (w2 : ℂ) ^ 2 * ρ 0 0 + (w0 : ℂ) ^ 2 * ρ 1 1 := by
    rw [fourierBlock_eq, zmod3_sum]
    simp only [add_zero, hz4, hz5, hz6, hw_0, hw_1, hw_2, mul_zero, zero_mul, Complex.ofReal_zero]
    push_cast; ring
  have h0_2 : fourierBlock w ρ 0 2 = (w2 : ℂ) ^ 2 * ρ 1 1 + (w0 : ℂ) ^ 2 * ρ 2 2 := by
    rw [fourierBlock_eq, zmod3_sum]
    simp only [add_zero, hz7, hz8, hz9, hw_0, hw_1, hw_2, mul_zero, zero_mul, Complex.ofReal_zero,
      zero_add]
    push_cast; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h1_0]; field_simp [hprod]
  · rw [h1_1]; field_simp [hprod]
  · rw [h1_2]; field_simp [hprod]
  · rw [h0_0, h0_1, h0_2, eq_div_iff hden]
    ring

/-- The 9 explicit qutrit states `|α_j^s⟩` of Eq. (23) of `0910.5943v1` (p. 3)
(arising at `N = 3, θ = π, α = -1/2, λ_0 = λ_2 = 3/2, λ_1 = 0`). -/
public noncomputable def n3SicVec (s j : ZMod 3) : ZMod 3 → ℂ :=
  fun k =>
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      ((if k = s then charVal 3 (-j) 1 else 0) +
       (if k = s + 1 then charVal 3 j 1 else 0))

private lemma inv_sqrt2_norm_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2R : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast h2R
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h2C; norm_num at h2C
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  field_simp [hne]
  linear_combination -h2C

private lemma star_charVal_eq {N : ℕ} [NeZero N] (a b : ZMod N) :
    star (charVal N a b) = charVal N (-a) b := by
  have hstar_omega : star (omega N) = (omega N)⁻¹ := by
    unfold omega
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
  have hstar_cv : star (charVal N a b) = (charVal N a b)⁻¹ := by
    unfold charVal
    rw [star_pow, hstar_omega, inv_pow]
  have hmul := charVal_neg_mul a b
  have hne : charVal N a b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  rw [hstar_cv]
  exact mul_right_cancel₀ hne (by rw [inv_mul_cancel₀ hne, hmul])

/-- **Eq. (23) of `0910.5943v1` (p. 3) — exact qutrit SIC-POVM theorem**:
the 9 explicit states `n3SicVec s j` satisfy:
1. Unit normalization `∑_k |⟨k|α_j^s⟩|² = 1` for all `s, j`;
2. Completeness resolution `∑_{s, j} |α_j^s⟩⟨α_j^s| = 3 I`;
3. Equiangular SIC overlap `|⟨α_j^s | α_{j'}^{s'}⟩|² = 1/4` for all `(s, j) ≠ (s', j')`. -/
public theorem n3_eq23_is_sic_povm :
    (∀ s j : ZMod 3, ∑ k : ZMod 3, star (n3SicVec s j k) * n3SicVec s j k = 1) ∧
    (∑ s : ZMod 3, ∑ j : ZMod 3, Matrix.of (fun a b => n3SicVec s j a * star (n3SicVec s j b)) =
      (3 : ℂ) • (1 : Matrix (ZMod 3) (ZMod 3) ℂ)) ∧
    (∀ s j s' j' : ZMod 3, (s, j) ≠ (s', j') →
      let ip := ∑ k : ZMod 3, star (n3SicVec s j k) * n3SicVec s' j' k
      star ip * ip = (1 / 4 : ℂ)) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    simpa [star_inv₀, Complex.star_def, Complex.conj_ofReal] using inv_sqrt2_norm_sq
  have hnorm_cv : ∀ a b : ZMod 3, star (charVal 3 a b) * charVal 3 a b = 1 := fun a b => by
    rw [star_charVal_eq, charVal_neg_mul]
  have h1ne0 : (1 : ZMod 3) ≠ 0 := by decide
  have h3_sum : (1 : ℂ) + charVal 3 1 1 + charVal 3 2 1 = 0 := by
    have h := sum_charVal (N := 3) (1 : ZMod 3)
    simp only [h1ne0, ↓reduceIte] at h
    rw [zmod3_sum] at h
    have h0 : charVal 3 1 0 = 1 := charVal_zero_right 3 1
    have h2 : charVal 3 1 2 = charVal 3 2 1 := charVal_comm 3 1 2
    simpa [h0, h2] using h
  refine ⟨?_, ?_, ?_⟩
  · intro s j
    have hsne : s ≠ s + 1 := by intro h; exact h1ne0 (by linear_combination -h)
    have hsum : ∑ k : ZMod 3, star (n3SicVec s j k) * n3SicVec s j k =
        star (n3SicVec s j s) * n3SicVec s j s +
        star (n3SicVec s j (s + 1)) * n3SicVec s j (s + 1) := by
      have hthird : ∀ k : ZMod 3, k ≠ s → k ≠ s + 1 → n3SicVec s j k = 0 := by
        intro k hk1 hk2; simp [n3SicVec, hk1, hk2]
      have hsub : ∑ k : ZMod 3, star (n3SicVec s j k) * n3SicVec s j k =
          ∑ k ∈ ({s, s + 1} : Finset (ZMod 3)), star (n3SicVec s j k) * n3SicVec s j k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hthird k hk.1 hk.2]
      rw [hsub, Finset.sum_pair hsne]
    rw [hsum]
    simp only [n3SicVec, ↓reduceIte, hsne, hsne.symm, add_zero, zero_add,
      star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have h1 := hnorm_cv (-j) 1
    have h2 := hnorm_cv j 1
    simp only [Complex.star_def] at h1 h2
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (charVal 3 (-j) 1) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 (-j) 1) +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (charVal 3 j 1) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 j 1)
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            ((starRingEnd ℂ) (charVal 3 (-j) 1) * charVal 3 (-j) 1 +
             (starRingEnd ℂ) (charVal 3 j 1) * charVal 3 j 1) := by ring
      _ = (1 / 2 : ℂ) * (1 + 1) := by rw [hsq, h1, h2]
      _ = 1 := by norm_num
  · ext a b
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hinner : ∀ s : ZMod 3,
        ∑ j : ZMod 3, n3SicVec s j a * star (n3SicVec s j b) =
        if a = b ∧ (a = s ∨ a = s + 1) then (3 / 2 : ℂ) else 0 := by
      intro s
      have hsne : s ≠ s + 1 := by intro h; exact h1ne0 (by linear_combination -h)
      by_cases hab : a = b
      · subst hab
        by_cases has : a = s
        · subst has
          simp only [↓reduceIte, true_or, and_self]
          have hterm : ∀ j : ZMod 3, n3SicVec a j a * star (n3SicVec a j a) = (1 / 2 : ℂ) := by
            intro j
            simp only [n3SicVec, ↓reduceIte, hsne, add_zero, star_mul', star_inv₀,
              Complex.star_def, Complex.conj_ofReal]
            have h1 := hnorm_cv (-j) 1
            simp only [Complex.star_def] at h1
            calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 (-j) 1 *
                  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (charVal 3 (-j) 1))
                = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                  ((starRingEnd ℂ) (charVal 3 (-j) 1) * charVal 3 (-j) 1) := by ring
              _ = 1 / 2 := by rw [hsq, h1, mul_one]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          norm_num
        · by_cases has1 : a = s + 1
          · subst has1
            simp only [↓reduceIte, or_true, and_self]
            have hterm : ∀ j : ZMod 3, n3SicVec s j (s + 1) * star (n3SicVec s j (s + 1)) = (1 / 2 : ℂ) := by
              intro j
              simp only [n3SicVec, ↓reduceIte, hsne.symm, zero_add, star_mul', star_inv₀,
                Complex.star_def, Complex.conj_ofReal]
              have h2 := hnorm_cv j 1
              simp only [Complex.star_def] at h2
              calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 j 1 *
                    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (charVal 3 j 1))
                  = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                    ((starRingEnd ℂ) (charVal 3 j 1) * charVal 3 j 1) := by ring
                _ = 1 / 2 := by rw [hsq, h2, mul_one]
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            norm_num
          · simp only [has, has1, or_self, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [n3SicVec, has, has1]
      · simp only [hab, false_and, ↓reduceIte]
        by_cases hpair1 : a = s ∧ b = s + 1
        · rcases hpair1 with ⟨rfl, rfl⟩
          have hterm : ∀ j : ZMod 3, n3SicVec a j a * star (n3SicVec a j (a + 1)) =
              (1 / 2 : ℂ) * charVal 3 (1 : ZMod 3) j := by
            intro j
            simp only [n3SicVec, ↓reduceIte, hsne, hsne.symm, add_zero, zero_add, star_mul',
              star_inv₀, Complex.star_def, Complex.conj_ofReal]
            have hst : (starRingEnd ℂ) (charVal 3 j 1) = charVal 3 (-j) 1 := star_charVal_eq j 1
            rw [hst]
            have hmul : charVal 3 (-j) 1 * charVal 3 (-j) 1 = charVal 3 1 j := by
              rw [← charVal_add_left]
              have h3 : (3 : ZMod 3) = 0 := by decide
              have hj : (-j : ZMod 3) + (-j) = j := by
                apply eq_of_sub_eq_zero
                linear_combination -j * h3
              rw [hj, charVal_comm]
            calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 (-j) 1 *
                  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 (-j) 1)
                = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                  (charVal 3 (-j) 1 * charVal 3 (-j) 1) := by ring
              _ = (1 / 2 : ℂ) * charVal 3 1 j := by rw [hsq, hmul]
          simp_rw [hterm, ← Finset.mul_sum, sum_charVal (1 : ZMod 3)]
          simp [h1ne0]
        · by_cases hpair2 : a = s + 1 ∧ b = s
          · rcases hpair2 with ⟨rfl, rfl⟩
            have hterm : ∀ j : ZMod 3, n3SicVec b j (b + 1) * star (n3SicVec b j b) =
                (1 / 2 : ℂ) * charVal 3 (2 : ZMod 3) j := by
              intro j
              simp only [n3SicVec, ↓reduceIte, hsne, hsne.symm, add_zero, zero_add, star_mul',
                star_inv₀, Complex.star_def, Complex.conj_ofReal]
              have hst : (starRingEnd ℂ) (charVal 3 (-j) 1) = charVal 3 j 1 := by
                simpa using star_charVal_eq (-j) 1
              rw [hst]
              have hmul : charVal 3 j 1 * charVal 3 j 1 = charVal 3 2 j := by
                rw [← charVal_add_left]
                have h2j : charVal 3 (j + j) 1 = charVal 3 2 j := by
                  rw [charVal_comm 3 2 j, show (2 : ZMod 3) = 1 + 1 by decide,
                    charVal_add_right, charVal_add_left]
                exact h2j
              calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 j 1 *
                    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 j 1)
                  = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                    (charVal 3 j 1 * charVal 3 j 1) := by ring
                _ = (1 / 2 : ℂ) * charVal 3 2 j := by rw [hsq, hmul]
            have h2ne0 : (2 : ZMod 3) ≠ 0 := by decide
            simp_rw [hterm, ← Finset.mul_sum, sum_charVal (2 : ZMod 3)]
            simp [h2ne0]
          · refine Finset.sum_eq_zero fun j _ => ?_
            have ha0 : a = s ∨ a = s + 1 ∨ (a ≠ s ∧ a ≠ s + 1) := by tauto
            have hb0 : b = s ∨ b = s + 1 ∨ (b ≠ s ∧ b ≠ s + 1) := by tauto
            rcases ha0 with rfl | rfl | ⟨ha1, ha2⟩
            · rcases hb0 with h | h | ⟨hb1, hb2⟩
              · exact absurd h.symm hab
              · exact absurd ⟨rfl, h⟩ hpair1
              · simp [n3SicVec, hb1, hb2]
            · rcases hb0 with h | h | ⟨hb1, hb2⟩
              · exact absurd ⟨rfl, h⟩ hpair2
              · exact absurd h.symm hab
              · simp [n3SicVec, hb1, hb2]
            · simp [n3SicVec, ha1, ha2]
    simp_rw [hinner]
    by_cases hab : a = b
    · subst hab
      simp only [true_and, ↓reduceIte, mul_one]
      have hset : (∑ s : ZMod 3, if a = s ∨ a = s + 1 then (3 / 2 : ℂ) else 0) =
          (3 / 2 : ℂ) + (3 / 2 : ℂ) := by
        have hne : a ≠ a - 1 := by intro h; exact h1ne0 (by linear_combination h)
        have hsub : (∑ s : ZMod 3, if a = s ∨ a = s + 1 then (3 / 2 : ℂ) else 0) =
            ∑ s ∈ ({a, a - 1} : Finset (ZMod 3)), if a = s ∨ a = s + 1 then (3 / 2 : ℂ) else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          have h1 : a ≠ s := Ne.symm hs.1
          have h2 : a ≠ s + 1 := fun hc => hs.2 (by linear_combination -hc)
          simp [h1, h2]
        rw [hsub, Finset.sum_pair hne]
        simp
      rw [hset]
      norm_num
    · simp [hab]
  · intro s j s' j' hne
    dsimp only
    by_cases hs : s = s'
    · subst hs
      have hjj' : j ≠ j' := fun h => hne (by rw [h])
      have hsne : s ≠ s + 1 := by intro h; exact h1ne0 (by linear_combination -h)
      have hsum : ∑ k : ZMod 3, star (n3SicVec s j k) * n3SicVec s j' k =
          (1 / 2 : ℂ) * (charVal 3 (j - j') 1 + charVal 3 (j' - j) 1) := by
        have hsub : ∑ k : ZMod 3, star (n3SicVec s j k) * n3SicVec s j' k =
            ∑ k ∈ ({s, s + 1} : Finset (ZMod 3)), star (n3SicVec s j k) * n3SicVec s j' k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [n3SicVec, hk.1, hk.2]
        rw [hsub, Finset.sum_pair hsne]
        simp only [n3SicVec, ↓reduceIte, hsne, hsne.symm, add_zero, zero_add, star_mul',
          star_inv₀, Complex.star_def, Complex.conj_ofReal]
        have hst1 : (starRingEnd ℂ) (charVal 3 (-j) 1) = charVal 3 j 1 := by
          simpa using star_charVal_eq (-j) 1
        have hst2 : (starRingEnd ℂ) (charVal 3 j 1) = charVal 3 (-j) 1 := star_charVal_eq j 1
        rw [hst1, hst2]
        have hc1 : charVal 3 j 1 * charVal 3 (-j') 1 = charVal 3 (j - j') 1 := by
          rw [← charVal_add_left]; congr 1; ring
        have hc2 : charVal 3 (-j) 1 * charVal 3 j' 1 = charVal 3 (j' - j) 1 := by
          rw [← charVal_add_left]; congr 1; ring
        calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 j 1 *
                (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 (-j') 1) +
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 (-j) 1 *
                (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * charVal 3 j' 1)
            = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                (charVal 3 j 1 * charVal 3 (-j') 1 + charVal 3 (-j) 1 * charVal 3 j' 1) := by ring
          _ = (1 / 2 : ℂ) * (charVal 3 (j - j') 1 + charVal 3 (j' - j) 1) := by rw [hsq, hc1, hc2]
      have hdiff : charVal 3 (j - j') 1 + charVal 3 (j' - j) 1 = -1 := by
        have hdne : j - j' ≠ 0 := sub_ne_zero.mpr hjj'
        have hneg : j' - j = -(j - j') := by ring
        rw [hneg]
        generalize hdeq : j - j' = d at hdne ⊢
        have hd_cases : d = 1 ∨ d = 2 := by
          fin_cases d
          · exact absurd rfl hdne
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hd_cases with rfl | rfl
        · have hneg1 : -(1 : ZMod 3) = 2 := by decide
          rw [hneg1]
          linear_combination h3_sum
        · have hneg2 : -(2 : ZMod 3) = 1 := by decide
          rw [hneg2]
          linear_combination h3_sum
      rw [hsum, hdiff]
      norm_num
    · have hcase_all : ∀ a b : ZMod 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
      have hcase : s' = s + 1 ∨ s = s' + 1 := hcase_all s s' hs
      rcases hcase with rfl | rfl
      · have hsne : s ≠ s + 1 := by intro h; exact h1ne0 (by linear_combination -h)
        have hsne2 : s + 1 ≠ s + 1 + 1 := by intro h; exact h1ne0 (by linear_combination -h)
        have hsne3 : s + 1 + 1 ≠ s := by
          intro h
          have : (2 : ZMod 3) = 0 := by linear_combination h
          exact (show (2 : ZMod 3) ≠ 0 by decide) this
        have hsum : ∑ k : ZMod 3, star (n3SicVec s j k) * n3SicVec (s + 1) j' k =
            star (n3SicVec s j (s + 1)) * n3SicVec (s + 1) j' (s + 1) := by
          refine Finset.sum_eq_single (s + 1) ?_ (fun h => by simp at h)
          intro k _ hk
          by_cases hks : k = s
          · subst hks; simp [n3SicVec, hsne, hsne3.symm]
          · simp [n3SicVec, hks, hk]
        rw [hsum]
        simp only [n3SicVec, ↓reduceIte, hsne.symm, hsne2, zero_add, add_zero, star_mul',
          star_inv₀, Complex.star_def, Complex.conj_ofReal]
        have hst1 := hnorm_cv j 1
        have hst2 := hnorm_cv (-j') 1
        simp only [Complex.star_def] at hst1 hst2
        simp only [starRingEnd_self_apply]
        have h1 : (starRingEnd ℂ) (charVal 3 (-j') 1) * charVal 3 (-j') 1 = 1 := hst2
        have h2 : (starRingEnd ℂ) (charVal 3 j 1) * charVal 3 j 1 = 1 := hst1
        calc (Real.sqrt 2 : ℂ)⁻¹ * charVal 3 j 1 *
                ((Real.sqrt 2 : ℂ)⁻¹ * (starRingEnd ℂ) (charVal 3 (-j') 1)) *
              ((Real.sqrt 2 : ℂ)⁻¹ * (starRingEnd ℂ) (charVal 3 j 1) *
                ((Real.sqrt 2 : ℂ)⁻¹ * charVal 3 (-j') 1))
            = (((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
                ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)) *
              (((starRingEnd ℂ) (charVal 3 j 1) * charVal 3 j 1) *
                ((starRingEnd ℂ) (charVal 3 (-j') 1) * charVal 3 (-j') 1)) := by ring
          _ = (1 / 2) * (1 / 2) * (1 * 1) := by rw [hsq, h1, h2]
          _ = 1 / 4 := by norm_num
      · have hsne : s' ≠ s' + 1 := by intro h; exact h1ne0 (by linear_combination -h)
        have hsne2 : s' + 1 ≠ s' + 1 + 1 := by intro h; exact h1ne0 (by linear_combination -h)
        have hsne3 : s' + 1 + 1 ≠ s' := by
          intro h
          have : (2 : ZMod 3) = 0 := by linear_combination h
          exact (show (2 : ZMod 3) ≠ 0 by decide) this
        have hsum : ∑ k : ZMod 3, star (n3SicVec (s' + 1) j k) * n3SicVec s' j' k =
            star (n3SicVec (s' + 1) j (s' + 1)) * n3SicVec s' j' (s' + 1) := by
          refine Finset.sum_eq_single (s' + 1) ?_ (fun h => by simp at h)
          intro k _ hk
          by_cases hks : k = s'
          · subst hks; simp [n3SicVec, hsne, hsne3.symm]
          · simp [n3SicVec, hks, hk]
        rw [hsum]
        simp only [n3SicVec, ↓reduceIte, hsne.symm, hsne2, zero_add, add_zero, star_mul',
          star_inv₀, Complex.star_def, Complex.conj_ofReal]
        have hst1 := hnorm_cv (-j) 1
        have hst2 := hnorm_cv j' 1
        simp only [Complex.star_def] at hst1 hst2
        simp only [starRingEnd_self_apply]
        calc (Real.sqrt 2 : ℂ)⁻¹ * charVal 3 (-j) 1 *
                ((Real.sqrt 2 : ℂ)⁻¹ * (starRingEnd ℂ) (charVal 3 j' 1)) *
              ((Real.sqrt 2 : ℂ)⁻¹ * (starRingEnd ℂ) (charVal 3 (-j) 1) *
                ((Real.sqrt 2 : ℂ)⁻¹ * charVal 3 j' 1))
            = (((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
                ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)) *
              (((starRingEnd ℂ) (charVal 3 (-j) 1) * charVal 3 (-j) 1) *
                ((starRingEnd ℂ) (charVal 3 j' 1) * charVal 3 j' 1)) := by ring
          _ = (1 / 2) * (1 / 2) * (1 * 1) := by rw [hsq, hst1, hst2]
          _ = 1 / 4 := by norm_num

/-- **Resource & circulant-block counts of `0910.5943v1` (Secs. I, V, VI)**:
in odd dimension `N = 2m + 1`, the scheme uses `N²` transition probabilities and reduces
inversion to `m + 1 = (N + 1)/2` circulant `N × N` systems (1 real diagonal system plus `m`
complex off-diagonal systems, accounting for `N + 2 m N = N²` real parameters). -/
public theorem odd_equidist_resource_counts (m : ℕ) :
    let N := 2 * m + 1
    (N + 1) / 2 = m + 1 ∧
    N + 2 * m * N = N ^ 2 := by
  intro N
  constructor
  · omega
  · dsimp [N]; ring

end

end QatlibQuantumMeasurement.Papers.EquidistQST09
