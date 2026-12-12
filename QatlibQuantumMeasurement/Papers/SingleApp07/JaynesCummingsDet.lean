module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import QatlibQuantumMeasurement.Papers.SingleApp07.AncillaPOVM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-Dimensional Jaynes–Cummings Dynamics and Single-Apparatus Determinant Positivity

Exact infinite-dimensional Fock-space formalization of Sections 2–3 and Appendix A
(Eqs. (2.9)–(2.11), (3.2)–(3.10), and (A1)–(A8)) of

  B. Mehmani, A. E. Allahverdyan, and Th. M. Nieuwenhuizen,
  *Quantum state tomography using a single apparatus*, arXiv:0708.1918v1.

We construct the exact Jaynes–Cummings unitary evolution blocks `U_n(t)` on every excitation
manifold `span{|+, n⟩, |-, n+1⟩}` together with the invariant vacuum state `|-, 0⟩`, prove block
unitarity and total excitation conservation `⟨σ_z⟩_t + 2 ⟨a† a⟩_t = ⟨σ_z⟩_0 + 2 ‖α‖²`, establish
absolute convergence of the infinite coherent-state Fock series for `(⟨σ_z⟩_t, ⟨a† a⟩_t, ⟨σ_z a† a⟩_t)`,
derive the exact 3×3 affine transfer matrix `M_jc(t)` and its closed-form determinant (confirming
both the double-sum structure of Eq. (3.9) and the exact prefactor `2 Δ g² e^{-2‖α‖²}` from Eq. (2.9)),
prove the leading small-time asymptotic `det(M_jc)(t) = (1/3) Δ g⁴ ‖α‖⁴ t⁵ + O(t⁷)`, deduce
`∃ t > 0, det(M_jc)(t) ≠ 0` whenever `g ≠ 0, Δ ≠ 0, α ≠ 0`, and compose with
`AncillaPOVM.qubit_unique_of_commuting_averages` to close single-apparatus qubit identifiability.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SingleApp07

open scoped Matrix

/-! ## Elementary Trigonometric Taylor Bounds for Small-Time Analysis -/

private lemma nonneg_on_nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact h0
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
    rw [(hderiv c).deriv] at hslope
    have hfc : 0 ≤ f' c := hpos c hc.1.le
    have hsub : f x - f 0 = f' c * x := by
      rw [hslope, sub_zero]; field_simp [hlt.ne']
    nlinarith

private lemma sin_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - (x - x ^ 3 / 6) ∧
      Real.sin x - (x - x ^ 3 / 6) ≤ x ^ 5 / 120 := by
  have h1 : ∀ y, 0 ≤ y → 0 ≤ y - Real.sin y :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))
      (fun y _ => by linarith [Real.cos_le_one y])
  have h2 : ∀ y, 0 ≤ y → 0 ≤ Real.cos y - (1 - y ^ 2 / 2) :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => by
        have hd := (Real.hasDerivAt_cos y).sub
          ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id' y).pow 2).div_const 2))
        convert hd using 1)
      (fun y hy => by linarith [h1 y hy])
  have h3 : ∀ y, 0 ≤ y → 0 ≤ Real.sin y - (y - y ^ 3 / 6) :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => by
        have hd := (Real.hasDerivAt_sin y).sub
          ((hasDerivAt_id' y).sub (((hasDerivAt_id' y).pow 3).div_const 6))
        convert hd using 1)
      (fun y hy => by linarith [h2 y hy])
  have h4 : ∀ y, 0 ≤ y → 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => by
        have hd := (((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id' y).pow 2).div_const 2)).add
          (((hasDerivAt_id' y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y)
        convert hd using 1)
      (fun y hy => by linarith [h3 y hy])
  have h5 : ∀ y, 0 ≤ y → 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => by
        have hd := (((hasDerivAt_id' y).sub (((hasDerivAt_id' y).pow 3).div_const 6)).add
          (((hasDerivAt_id' y).pow 5).div_const 120)).sub (Real.hasDerivAt_sin y)
        convert hd using 1)
      (fun y hy => by linarith [h4 y hy])
  exact ⟨h3 x hx, by linarith [h5 x hx]⟩

private lemma sin_half_sq_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x ^ 2 / 4 - x ^ 4 / 48) - Real.sin (x / 2) ^ 2 + x ^ 6 / 1440 ∧
      0 ≤ Real.sin (x / 2) ^ 2 - (x ^ 2 / 4 - x ^ 4 / 48) := by
  have hhalf : Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 := by
    have hcos := Real.cos_two_mul (x / 2)
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos
    linarith
  have h1 : ∀ y, 0 ≤ y → 0 ≤ y - Real.sin y :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))
      (fun y _ => by linarith [Real.cos_le_one y])
  have h2 : ∀ y, 0 ≤ y → 0 ≤ Real.cos y - (1 - y ^ 2 / 2) :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => by
        have hd := (Real.hasDerivAt_cos y).sub
          ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id' y).pow 2).div_const 2))
        convert hd using 1)
      (fun y hy => by linarith [h1 y hy])
  have h3 : ∀ y, 0 ≤ y → 0 ≤ Real.sin y - (y - y ^ 3 / 6) :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => by
        have hd := (Real.hasDerivAt_sin y).sub
          ((hasDerivAt_id' y).sub (((hasDerivAt_id' y).pow 3).div_const 6))
        convert hd using 1)
      (fun y hy => by linarith [h2 y hy])
  have h4 : ∀ y, 0 ≤ y → 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => by
        have hd := (((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id' y).pow 2).div_const 2)).add
          (((hasDerivAt_id' y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y)
        convert hd using 1)
      (fun y hy => by linarith [h3 y hy])
  have h5 : ∀ y, 0 ≤ y → 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => by
        have hd := (((hasDerivAt_id' y).sub (((hasDerivAt_id' y).pow 3).div_const 6)).add
          (((hasDerivAt_id' y).pow 5).div_const 120)).sub (Real.hasDerivAt_sin y)
        convert hd using 1)
      (fun y hy => by linarith [h4 y hy])
  have h6 : ∀ y, 0 ≤ y → 0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) :=
    nonneg_on_nonneg_of_deriv (by simp)
      (fun y => by
        have hd := (Real.hasDerivAt_cos y).sub
          ((((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id' y).pow 2).div_const 2)).add
            (((hasDerivAt_id' y).pow 4).div_const 24)).sub
            (((hasDerivAt_id' y).pow 6).div_const 720))
        convert hd using 1)
      (fun y hy => by linarith [h5 y hy])
  rw [hhalf]
  exact ⟨by linarith [h6 x hx], by linarith [h4 x hx]⟩

/-! ## Poisson Coherent-State Weights and Moments (Eqs. (3.2) and (A3)) -/

/-- Exact Poisson photon-number weight `c_n = e^{-‖α‖²} ‖α‖^{2n} / n!` of the coherent state
`|α⟩` (Eq. (3.2) and corrected Eq. (A3), using `‖α‖^{2n}` rather than `α^{2n}`). -/
noncomputable def poissonWeight (a2 : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a2) * (a2 ^ n / (n.factorial : ℝ))

theorem poissonWeight_nonneg {a2 : ℝ} (ha : 0 ≤ a2) (n : ℕ) : 0 ≤ poissonWeight a2 n := by
  unfold poissonWeight
  positivity

private lemma summable_pow_div_factorial_mul_natPow (a2 : ℝ) (ha : 0 ≤ a2) :
    ∀ k : ℕ, Summable fun n : ℕ => (n : ℝ) ^ k * (a2 ^ n / (n.factorial : ℝ)) := by
  intro k
  induction k with
  | zero =>
    simpa using Real.summable_pow_div_factorial a2
  | succ k ih =>
    rw [← summable_nat_add_iff 1]
    have hrew : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (k + 1) * (a2 ^ (n + 1) / ((n + 1).factorial : ℝ))) =
        fun n : ℕ => a2 * (((n : ℝ) + 1) ^ k * (a2 ^ n / (n.factorial : ℝ))) := by
      ext n
      rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [pow_succ]
      field_simp [hn1, hfac]
    rw [hrew]
    refine Summable.mul_left a2 ?_
    have hbound : ∀ n : ℕ, ‖((n : ℝ) + 1) ^ k * (a2 ^ n / (n.factorial : ℝ))‖ ≤
        (2 : ℝ) ^ k * ((n : ℝ) ^ k * (a2 ^ n / (n.factorial : ℝ)) + (a2 ^ n / (n.factorial : ℝ))) := by
      intro n
      have hnn : 0 ≤ ((n : ℝ) + 1) ^ k * (a2 ^ n / (n.factorial : ℝ)) := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hpow : ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
        by_cases hn0 : n = 0
        · subst hn0
          simp only [Nat.cast_zero, zero_add, one_pow]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ k := pow_nonneg (le_refl 0) k
          nlinarith
        · have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
          have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
          calc ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k :=
                pow_le_pow_left₀ (by positivity) hle k
            _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
            _ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have hfac_nn : 0 ≤ a2 ^ n / (n.factorial : ℝ) := by positivity
      calc ((n : ℝ) + 1) ^ k * (a2 ^ n / (n.factorial : ℝ))
          ≤ ((2 : ℝ) ^ k * ((n : ℝ) ^ k + 1)) * (a2 ^ n / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow hfac_nn
        _ = (2 : ℝ) ^ k * ((n : ℝ) ^ k * (a2 ^ n / (n.factorial : ℝ)) + (a2 ^ n / (n.factorial : ℝ))) := by
            ring
    have hdom : Summable fun n : ℕ =>
        (2 : ℝ) ^ k * ((n : ℝ) ^ k * (a2 ^ n / (n.factorial : ℝ)) + (a2 ^ n / (n.factorial : ℝ))) :=
      (ih.add (Real.summable_pow_div_factorial a2)).mul_left ((2 : ℝ) ^ k)
    exact Summable.of_norm_bounded hdom hbound

theorem summable_poissonWeight_mul_natPow {a2 : ℝ} (ha : 0 ≤ a2) (k : ℕ) :
    Summable fun n : ℕ => (n : ℝ) ^ k * poissonWeight a2 n := by
  have h : (fun n : ℕ => (n : ℝ) ^ k * poissonWeight a2 n) =
      fun n : ℕ => Real.exp (-a2) * ((n : ℝ) ^ k * (a2 ^ n / (n.factorial : ℝ))) := by
    ext n; unfold poissonWeight; ring
  rw [h]
  exact (summable_pow_div_factorial_mul_natPow a2 ha k).mul_left (Real.exp (-a2))

theorem summable_poissonWeight {a2 : ℝ} (ha : 0 ≤ a2) : Summable (poissonWeight a2) := by
  simpa using summable_poissonWeight_mul_natPow ha 0

theorem tsum_poissonWeight (a2 : ℝ) : ∑' n : ℕ, poissonWeight a2 n = 1 := by
  unfold poissonWeight
  have hexp : ∑' n : ℕ, a2 ^ n / (n.factorial : ℝ) = Real.exp a2 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem tsum_nat_mul_poissonWeight {a2 : ℝ} (ha : 0 ≤ a2) :
    ∑' n : ℕ, (n : ℝ) * poissonWeight a2 n = a2 := by
  have hs : Summable fun n : ℕ => (n : ℝ) * poissonWeight a2 n := by
    simpa using summable_poissonWeight_mul_natPow ha 1
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hrew : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonWeight a2 (n + 1)) =
      fun n : ℕ => a2 * poissonWeight a2 n := by
    ext n
    unfold poissonWeight
    rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hfac]
  rw [hrew, tsum_mul_left, tsum_poissonWeight, mul_one]

theorem tsum_natSq_mul_poissonWeight {a2 : ℝ} (ha : 0 ≤ a2) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * poissonWeight a2 n = a2 ^ 2 + a2 := by
  have hs : Summable fun n : ℕ => (n : ℝ) ^ 2 * poissonWeight a2 n :=
    summable_poissonWeight_mul_natPow ha 2
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add]
  have hrew : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * poissonWeight a2 (n + 1)) =
      fun n : ℕ => a2 * ((n : ℝ) * poissonWeight a2 n + poissonWeight a2 n) := by
    ext n
    unfold poissonWeight
    rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hfac]
    ring
  rw [hrew, tsum_mul_left,
    Summable.tsum_add (by simpa using summable_poissonWeight_mul_natPow ha 1)
      (summable_poissonWeight ha),
    tsum_nat_mul_poissonWeight ha, tsum_poissonWeight]
  ring

/-! ## Exact Jaynes–Cummings Fock-Space Unitary Blocks (Eqs. (2.9)–(2.11), (3.10)) -/

/-- Exact Rabi frequency `Ω_n = √(4 (n + 1) g² + Δ²)` in the `n`-th excitation manifold (Eq. (3.10), (A4)). -/
noncomputable def rabiFreq (g Δ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (4 * ((n : ℝ) + 1) * g ^ 2 + Δ ^ 2)

theorem rabiFreq_pos {g Δ : ℝ} (hg : g ≠ 0) (n : ℕ) : 0 < rabiFreq g Δ n := by
  unfold rabiFreq
  refine Real.sqrt_pos.mpr ?_
  have h1 : 0 < 4 * ((n : ℝ) + 1) * g ^ 2 := by positivity
  linarith [sq_nonneg Δ]

theorem rabiFreq_sq (g Δ : ℝ) (n : ℕ) :
    rabiFreq g Δ n ^ 2 = 4 * ((n : ℝ) + 1) * g ^ 2 + Δ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Upper-left matrix element `u_n(t) = cos(Ω_n t / 2) - i (Δ / Ω_n) sin(Ω_n t / 2)` of the
Jaynes–Cummings unitary block Eq. (2.9) (up to the common block phase `e^{-i ν t (n + 1/2)}`). -/
noncomputable def jcBlockU (g Δ t : ℝ) (n : ℕ) : ℂ :=
  ((Real.cos (rabiFreq g Δ n * t / 2) : ℝ) : ℂ) -
    Complex.I * (((Δ / rabiFreq g Δ n) * Real.sin (rabiFreq g Δ n * t / 2) : ℝ) : ℂ)

/-- Off-diagonal coupling amplitude `v_n(t) = -i (2 g √(n+1) / Ω_n) sin(Ω_n t / 2)` of the
Jaynes–Cummings unitary block Eq. (2.9). -/
noncomputable def jcBlockV (g Δ t : ℝ) (n : ℕ) : ℂ :=
  -Complex.I *
    (((2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) * Real.sin (rabiFreq g Δ n * t / 2) : ℝ) : ℂ)

/-- Exact 2×2 Jaynes–Cummings evolution unitary `U_n(t)` on `span{|+, n⟩, |-, n+1⟩}` (Eq. (2.9)). -/
noncomputable def jcBlockUnitary (g Δ t : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![jcBlockU g Δ t n, jcBlockV g Δ t n; jcBlockV g Δ t n, star (jcBlockU g Δ t n)]

private lemma jcBlock_normSq_sum {g Δ : ℝ} (hg : g ≠ 0) (t : ℝ) (n : ℕ) :
    star (jcBlockU g Δ t n) * jcBlockU g Δ t n + star (jcBlockV g Δ t n) * jcBlockV g Δ t n = 1 := by
  have hOm_ne : rabiFreq g Δ n ≠ 0 := (rabiFreq_pos hg n).ne'
  have hOm_sq : rabiFreq g Δ n ^ 2 = 4 * ((n : ℝ) + 1) * g ^ 2 + Δ ^ 2 := rabiFreq_sq g Δ n
  have hn1_sq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hsc : Real.cos (rabiFreq g Δ n * t / 2) ^ 2 + Real.sin (rabiFreq g Δ n * t / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hreal :
      Real.cos (rabiFreq g Δ n * t / 2) ^ 2 +
        ((Δ / rabiFreq g Δ n) * Real.sin (rabiFreq g Δ n * t / 2)) ^ 2 +
        ((2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) *
          Real.sin (rabiFreq g Δ n * t / 2)) ^ 2 = 1 := by
    have hcoeff : (Δ / rabiFreq g Δ n) ^ 2 + (2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) ^ 2 = 1 := by
      field_simp [hOm_ne]
      rw [hOm_sq, hn1_sq]
      ring
    calc Real.cos (rabiFreq g Δ n * t / 2) ^ 2 +
            ((Δ / rabiFreq g Δ n) * Real.sin (rabiFreq g Δ n * t / 2)) ^ 2 +
            ((2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) *
              Real.sin (rabiFreq g Δ n * t / 2)) ^ 2
        = Real.cos (rabiFreq g Δ n * t / 2) ^ 2 +
            ((Δ / rabiFreq g Δ n) ^ 2 + (2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) ^ 2) *
              Real.sin (rabiFreq g Δ n * t / 2) ^ 2 := by ring
      _ = Real.cos (rabiFreq g Δ n * t / 2) ^ 2 + Real.sin (rabiFreq g Δ n * t / 2) ^ 2 := by
            rw [hcoeff, one_mul]
      _ = 1 := hsc
  have hC : ((Real.cos (rabiFreq g Δ n * t / 2) ^ 2 +
        ((Δ / rabiFreq g Δ n) * Real.sin (rabiFreq g Δ n * t / 2)) ^ 2 +
        ((2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) *
          Real.sin (rabiFreq g Δ n * t / 2)) ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast hreal
  rw [← hC]
  simp only [jcBlockU, jcBlockV, map_sub, map_mul, map_neg, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul]
  ring_nf
  simp [Complex.I_sq]

/-- Exact unitarity of every Fock-space Jaynes–Cummings block `U_n(t)` (Eqs. (2.9) and (2.11)). -/
theorem jcBlockUnitary_unitary {g Δ : ℝ} (hg : g ≠ 0) (t : ℝ) (n : ℕ) :
    (jcBlockUnitary g Δ t n)ᴴ * jcBlockUnitary g Δ t n = 1 ∧
      jcBlockUnitary g Δ t n * (jcBlockUnitary g Δ t n)ᴴ = 1 := by
  have hnorm : (starRingEnd ℂ) (jcBlockU g Δ t n) * jcBlockU g Δ t n +
      (starRingEnd ℂ) (jcBlockV g Δ t n) * jcBlockV g Δ t n = 1 := by
    simpa [Complex.star_def] using jcBlock_normSq_sum (Δ := Δ) hg t n
  have hV_skew : (starRingEnd ℂ) (jcBlockV g Δ t n) = -jcBlockV g Δ t n := by
    unfold jcBlockV
    rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jcBlockUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hnorm
    · rw [hV_skew]; ring
    · rw [hV_skew]; ring
    · linear_combination hnorm

/-- Post-interaction population `p_{+, n}(t)` of state `|+, n⟩` inside the `n`-th excitation block
for an initial qubit Bloch vector `(bx, by, bz)` and coherent field `|α⟩`. -/
noncomputable def jcBlockPopPlus (g Δ : ℝ) (α : ℂ) (t bx by_ bz : ℝ) (n : ℕ) : ℝ :=
  let a2 := ‖α‖ ^ 2
  let c := poissonWeight a2 n
  let c1 := poissonWeight a2 (n + 1)
  let Om := rabiFreq g Δ n
  let sinSq := Real.sin (Om * t / 2) ^ 2
  let probFlip := 4 * ((n : ℝ) + 1) * g ^ 2 * sinSq / Om ^ 2
  let z : ℂ := ((Real.sin (Om * t) / (2 * Om) : ℝ) : ℂ) -
    Complex.I * (((Δ * sinSq / Om ^ 2) : ℝ) : ℂ)
  ((1 + bz) / 2) * c * (1 - probFlip) +
    ((1 - bz) / 2) * c1 * probFlip +
    2 * g * c * (-(star α * z).im * bx + (star α * z).re * by_)

/-- Post-interaction population `p_{-, n+1}(t)` of state `|-, n+1⟩` inside the `n`-th excitation
block. -/
noncomputable def jcBlockPopMinus (g Δ : ℝ) (α : ℂ) (t bx by_ bz : ℝ) (n : ℕ) : ℝ :=
  let a2 := ‖α‖ ^ 2
  ((1 + bz) / 2) * poissonWeight a2 n + ((1 - bz) / 2) * poissonWeight a2 (n + 1) -
    jcBlockPopPlus g Δ α t bx by_ bz n

/-- Exact agreement of `jcBlockPopPlus` with the `(0, 0)` diagonal entry of
`U_n(t) ρ_block(0) U_n(t)†` in the `n`-th Jaynes–Cummings excitation manifold. -/
theorem jcBlockPopPlus_eq_evolved_entry {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t bx by_ bz : ℝ) (n : ℕ) :
    let a2 := ‖α‖ ^ 2
    let amp := fun k : ℕ => ((Real.exp (-a2 / 2) / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) * α ^ k
    let ρblk : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(((1 + bz) / 2 : ℝ) : ℂ) * (amp n * star (amp n)),
         (((bx : ℂ) - Complex.I * (by_ : ℂ)) / 2) * (amp n * star (amp (n + 1)));
         (((bx : ℂ) + Complex.I * (by_ : ℂ)) / 2) * (amp (n + 1) * star (amp n)),
         (((1 - bz) / 2 : ℝ) : ℂ) * (amp (n + 1) * star (amp (n + 1)))]
    (jcBlockUnitary g Δ t n * ρblk * (jcBlockUnitary g Δ t n)ᴴ) 0 0 =
      (jcBlockPopPlus g Δ α t bx by_ bz n : ℂ) := by
  intro a2 amp ρblk
  have hOm_ne : rabiFreq g Δ n ≠ 0 := (rabiFreq_pos hg n).ne'
  have hOm_sq : rabiFreq g Δ n ^ 2 = 4 * ((n : ℝ) + 1) * g ^ 2 + Δ ^ 2 := rabiFreq_sq g Δ n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_sq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn1_pos.le
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hamp_sq : ∀ k : ℕ, amp k * star (amp k) = (poissonWeight a2 k : ℂ) := fun k => by
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hnorm_pow : α ^ k * star (α ^ k) = ((a2 ^ k : ℝ) : ℂ) := by
      rw [star_pow, ← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [a2]
    have hexp_sq : Real.exp (-a2 / 2) * Real.exp (-a2 / 2) = Real.exp (-a2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [amp, map_mul, Complex.star_def, Complex.conj_ofReal]
    calc (((Real.exp (-a2 / 2) / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) * α ^ k) *
            (((Real.exp (-a2 / 2) / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (α ^ k))
        = (((Real.exp (-a2 / 2) / Real.sqrt (k.factorial : ℝ)) *
            (Real.exp (-a2 / 2) / Real.sqrt (k.factorial : ℝ)) : ℝ) : ℂ) * (α ^ k * star (α ^ k)) := by
            simp only [Complex.ofReal_mul, Complex.star_def]; ring
      _ = ((Real.exp (-a2) / (k.factorial : ℝ) : ℝ) : ℂ) * ((a2 ^ k : ℝ) : ℂ) := by
            rw [hnorm_pow]
            congr 2
            rw [div_mul_div_comm, hexp_sq, Real.mul_self_sqrt hk_pos.le]
      _ = (poissonWeight a2 k : ℂ) := by
            unfold poissonWeight; push_cast; ring
  have hamp_off : amp n * star (amp (n + 1)) =
      (poissonWeight a2 n : ℂ) * (star α / ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) := by
    have hsucc : Real.sqrt (((n + 1).factorial : ℝ)) =
        Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.sqrt_mul (by positivity)]
    have hnorm_pow : α ^ n * star (α ^ (n + 1)) = ((a2 ^ n : ℝ) : ℂ) * star α := by
      rw [pow_succ, star_mul', star_pow, ← mul_assoc, ← mul_pow,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [a2]
    have hexp_sq : Real.exp (-a2 / 2) * Real.exp (-a2 / 2) = Real.exp (-a2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [amp, map_mul, Complex.star_def, Complex.conj_ofReal]
    calc (((Real.exp (-a2 / 2) / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) * α ^ n) *
            (((Real.exp (-a2 / 2) / Real.sqrt ((n + 1).factorial : ℝ) : ℝ) : ℂ) *
              (starRingEnd ℂ) (α ^ (n + 1)))
        = (((Real.exp (-a2 / 2) / Real.sqrt (n.factorial : ℝ)) *
            (Real.exp (-a2 / 2) / Real.sqrt ((n + 1).factorial : ℝ)) : ℝ) : ℂ) *
            (α ^ n * star (α ^ (n + 1))) := by
            simp only [Complex.ofReal_mul, Complex.star_def]; ring
      _ = ((Real.exp (-a2) / ((n.factorial : ℝ) * Real.sqrt ((n : ℝ) + 1)) : ℝ) : ℂ) *
            (((a2 ^ n : ℝ) : ℂ) * star α) := by
            rw [hnorm_pow]
            congr 2
            rw [div_mul_div_comm, hexp_sq, hsucc]
            have hsq : Real.sqrt (n.factorial : ℝ) * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ)) =
                (n.factorial : ℝ) * Real.sqrt ((n : ℝ) + 1) := by
              rw [mul_left_comm, Real.mul_self_sqrt hfac_pos.le, mul_comm]
            rw [hsq]
      _ = (poissonWeight a2 n : ℂ) * (star α / ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) := by
            unfold poissonWeight; push_cast; ring
  have hU_sq : jcBlockU g Δ t n * star (jcBlockU g Δ t n) =
      ((1 - 4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 : ℝ) : ℂ) := by
    have hV_sq : star (jcBlockV g Δ t n) * jcBlockV g Δ t n =
        ((4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 : ℝ) : ℂ) := by
      simp only [jcBlockV, map_mul, map_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      have hR : ((2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) *
            Real.sin (rabiFreq g Δ n * t / 2)) ^ 2 =
          4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 := by
        field_simp [hOm_ne]
        rw [hn1_sq]
        ring
      have hC : ((((2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) *
            Real.sin (rabiFreq g Δ n * t / 2)) ^ 2 : ℝ) : ℂ) =
          ((4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hR
      rw [← hC]
      push_cast
      ring_nf
      simp [Complex.I_sq]
    have hsum := jcBlock_normSq_sum (Δ := Δ) hg t n
    rw [mul_comm (star (jcBlockU g Δ t n)), hV_sq] at hsum
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination hsum
  have hV_sq : jcBlockV g Δ t n * star (jcBlockV g Δ t n) =
      ((4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 : ℝ) : ℂ) := by
    have hsum := jcBlock_normSq_sum (Δ := Δ) hg t n
    rw [mul_comm (star (jcBlockU g Δ t n)), mul_comm (star (jcBlockV g Δ t n)), hU_sq,
      Complex.ofReal_sub, Complex.ofReal_one] at hsum
    linear_combination hsum
  -- Expand the (0,0) entry of U ρblk Uᴴ
  have hentry : (jcBlockUnitary g Δ t n * ρblk * (jcBlockUnitary g Δ t n)ᴴ) 0 0 =
      jcBlockU g Δ t n * star (jcBlockU g Δ t n) * ρblk 0 0 +
      jcBlockV g Δ t n * star (jcBlockV g Δ t n) * ρblk 1 1 +
      (jcBlockU g Δ t n * star (jcBlockV g Δ t n) * ρblk 0 1 +
       star (jcBlockU g Δ t n * star (jcBlockV g Δ t n) * ρblk 0 1)) := by
    have h10 : ρblk 1 0 = star (ρblk 0 1) := by
      simp [ρblk, mul_comm]
    simp only [jcBlockUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h10, star_mul', star_star]
    ring
  rw [hentry, hU_sq, hV_sq]
  -- Evaluate the cross term U * V* * ρblk 0 1
  set z : ℂ := ((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
    Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ)
  have hUV : jcBlockU g Δ t n * star (jcBlockV g Δ t n) =
      Complex.I * ((2 * g * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * z := by
    have hsin2 : Real.sin (rabiFreq g Δ n * t) =
        2 * Real.sin (rabiFreq g Δ n * t / 2) * Real.cos (rabiFreq g Δ n * t / 2) := by
      simpa [show 2 * (rabiFreq g Δ n * t / 2) = rabiFreq g Δ n * t by ring] using
        Real.sin_two_mul (rabiFreq g Δ n * t / 2)
    have hre : (2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) *
          Real.sin (rabiFreq g Δ n * t / 2) * Real.cos (rabiFreq g Δ n * t / 2) =
        (2 * g * Real.sqrt ((n : ℝ) + 1)) * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n)) := by
      rw [hsin2]; field_simp [hOm_ne]
    have him : (2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) *
          Real.sin (rabiFreq g Δ n * t / 2) * ((Δ / rabiFreq g Δ n) * Real.sin (rabiFreq g Δ n * t / 2)) =
        (2 * g * Real.sqrt ((n : ℝ) + 1)) * (Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
      field_simp [hOm_ne]
    have hreC : (((2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) *
          Real.sin (rabiFreq g Δ n * t / 2) * Real.cos (rabiFreq g Δ n * t / 2) : ℝ) : ℂ) =
        (((2 * g * Real.sqrt ((n : ℝ) + 1)) *
          (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n)) : ℝ) : ℂ) := by exact_mod_cast hre
    have himC : (((2 * g * Real.sqrt ((n : ℝ) + 1) / rabiFreq g Δ n) *
          Real.sin (rabiFreq g Δ n * t / 2) *
          ((Δ / rabiFreq g Δ n) * Real.sin (rabiFreq g Δ n * t / 2)) : ℝ) : ℂ) =
        (((2 * g * Real.sqrt ((n : ℝ) + 1)) *
          (Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ) := by
      exact_mod_cast him
    unfold jcBlockU jcBlockV
    simp only [z, map_mul, map_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have hexp : ∀ a b c : ℝ,
        ((a : ℂ) - Complex.I * (b : ℂ)) * (- -Complex.I * (c : ℂ)) =
          Complex.I * ((c * a : ℝ) : ℂ) + ((c * b : ℝ) : ℂ) := fun a b c => by
      push_cast
      linear_combination -(b : ℂ) * (c : ℂ) * Complex.I_sq
    have hstep : ∀ u v w : ℝ,
        Complex.I * ((u * v : ℝ) : ℂ) + ((u * w : ℝ) : ℂ) =
          Complex.I * (u : ℂ) * ((v : ℂ) - Complex.I * (w : ℂ)) := fun u v w => by
      push_cast
      linear_combination (u : ℂ) * (w : ℂ) * Complex.I_sq
    rw [hexp, hreC, himC, hstep]
  have hcross : jcBlockU g Δ t n * star (jcBlockV g Δ t n) * ρblk 0 1 +
      star (jcBlockU g Δ t n * star (jcBlockV g Δ t n) * ρblk 0 1) =
      ((2 * g * poissonWeight a2 n * (-(star α * z).im * bx + (star α * z).re * by_) : ℝ) : ℂ) := by
    have hrt_ne : ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hn1_pos).ne'
    have hterm : jcBlockU g Δ t n * star (jcBlockV g Δ t n) * ρblk 0 1 =
        (g * poissonWeight a2 n : ℂ) * (Complex.I * ((bx : ℂ) - Complex.I * (by_ : ℂ)) * (star α * z)) := by
      simp only [ρblk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hamp_off, hUV]
      push_cast
      field_simp [hrt_ne]
    rw [hterm]
    set w : ℂ := star α * z
    have hre_add : ∀ u : ℂ, u + star u = ((2 * u.re : ℝ) : ℂ) := fun u => by
      rw [Complex.star_def, Complex.add_conj]
    rw [hre_add]
    have hre_calc :
        (((g * poissonWeight a2 n : ℂ) * (Complex.I * ((bx : ℂ) - Complex.I * (by_ : ℂ)) * w)).re) =
        g * poissonWeight a2 n * (-w.im * bx + w.re * by_) := by
      have hgp : (g * poissonWeight a2 n : ℂ) = ((g * poissonWeight a2 n : ℝ) : ℂ) := by push_cast; rfl
      rw [hgp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre_calc]
    push_cast
    ring
  rw [hcross]
  simp only [ρblk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hamp_sq, jcBlockPopPlus, a2, z]
  push_cast; ring

/-! ## Exact Infinite-Dimensional Expectations, Transfer Matrix, and Conservation Law (Eqs. (3.8), (A1)–(A8)) -/

/-- Exact Fock-space auxiliary series `f₁(t) = ∑' n, c_n sin(Ω_n t) / (2 Ω_n)`. -/
noncomputable def jcF1 (g Δ : ℝ) (α : ℂ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))

/-- Exact Fock-space auxiliary series `f₂(t) = ∑' n, c_n sin²(Ω_n t / 2) / Ω_n²`. -/
noncomputable def jcF2 (g Δ : ℝ) (α : ℂ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)

/-- Exact photon-number-weighted series `g₁(t) = ∑' n, n c_n sin(Ω_n t) / (2 Ω_n)`. -/
noncomputable def jcG1 (g Δ : ℝ) (α : ℂ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
    (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))

/-- Exact photon-number-weighted series `g₂(t) = ∑' n, n c_n sin²(Ω_n t / 2) / Ω_n²`. -/
noncomputable def jcG2 (g Δ : ℝ) (α : ℂ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
    (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)

/-- Exact complex coherent-state sums `S = ∑' n, c_n z_n` and `T = ∑' n, (2 n + 1) c_n z_n`
governing the `(⟨σ_x⟩₀, ⟨σ_y⟩₀)` couplings in Eqs. (A1), (A5), and (A7). -/
noncomputable def jcSumS (g Δ : ℝ) (α : ℂ) (t : ℝ) : ℂ :=
  star α * ((jcF1 g Δ α t : ℂ) - Complex.I * ((Δ * jcF2 g Δ α t : ℝ) : ℂ))

noncomputable def jcSumT (g Δ : ℝ) (α : ℂ) (t : ℝ) : ℂ :=
  star α *
    (((2 * jcG1 g Δ α t + jcF1 g Δ α t : ℝ) : ℂ) -
      Complex.I * ((Δ * (2 * jcG2 g Δ α t + jcF2 g Δ α t) : ℝ) : ℂ))

/-- Exact spin-flip probability weighted series for the `⟨σ_z⟩₀` column and constant offsets. -/
noncomputable def jcFlipSum (g Δ : ℝ) (t : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, w n * (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)

private lemma probFlip_le_one {g Δ : ℝ} (hg : g ≠ 0) (t : ℝ) (n : ℕ) :
    0 ≤ 4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 ∧
    4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 ≤ 1 := by
  have hOm_pos : 0 < rabiFreq g Δ n ^ 2 := pow_pos (rabiFreq_pos hg n) 2
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hOm_pos, rabiFreq_sq]
  have hsin : Real.sin (rabiFreq g Δ n * t / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  nlinarith [sq_nonneg Δ, show 0 ≤ 4 * ((n : ℝ) + 1) * g ^ 2 by positivity]

private lemma sin_div_rabi_bound {g Δ : ℝ} (hg : g ≠ 0) (t : ℝ) (n : ℕ) :
    |Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n)| ≤ 1 / (4 * |g|) := by
  have hOm_ge : 2 * |g| ≤ rabiFreq g Δ n := by
    unfold rabiFreq
    have hsq : (2 * |g|) ^ 2 ≤ 4 * ((n : ℝ) + 1) * g ^ 2 + Δ ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg g, sq_nonneg Δ, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc 2 * |g| = Real.sqrt ((2 * |g|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (4 * ((n : ℝ) + 1) * g ^ 2 + Δ ^ 2) := Real.sqrt_le_sqrt hsq
  have hg_pos : 0 < |g| := abs_pos.mpr hg
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (rabiFreq_pos hg n)]
  calc |Real.sin (rabiFreq g Δ n * t)| / (2 * rabiFreq g Δ n)
      ≤ 1 / (2 * rabiFreq g Δ n) :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
          (mul_nonneg (by norm_num) (rabiFreq_pos hg n).le)
    _ ≤ 1 / (2 * (2 * |g|)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = 1 / (4 * |g|) := by ring

private lemma sinSq_div_rabiSq_bound {g Δ : ℝ} (hg : g ≠ 0) (t : ℝ) (n : ℕ) :
    |Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2| ≤ 1 / (4 * g ^ 2) := by
  have hOm_sq : 4 * g ^ 2 ≤ rabiFreq g Δ n ^ 2 := by
    rw [rabiFreq_sq]; nlinarith [sq_nonneg g, sq_nonneg Δ, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hg2_pos : 0 < 4 * g ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hg)
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2
      ≤ 1 / rabiFreq g Δ n ^ 2 := div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)
    _ ≤ 1 / (4 * g ^ 2) := one_div_le_one_div_of_le hg2_pos hOm_sq

theorem summable_jcF1 {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t : ℝ) :
    Summable fun n : ℕ =>
      poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n)) := by
  have hdom : Summable fun n : ℕ => (1 / (4 * |g|)) * poissonWeight (‖α‖ ^ 2) n :=
    (summable_poissonWeight (sq_nonneg ‖α‖)).mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) n)]
  have hb := sin_div_rabi_bound (Δ := Δ) hg t n
  calc poissonWeight (‖α‖ ^ 2) n * |Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n)|
      ≤ poissonWeight (‖α‖ ^ 2) n * (1 / (4 * |g|)) :=
        mul_le_mul_of_nonneg_left hb (poissonWeight_nonneg (sq_nonneg ‖α‖) n)
    _ = 1 / (4 * |g|) * poissonWeight (‖α‖ ^ 2) n := mul_comm _ _

theorem summable_jcF2 {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t : ℝ) :
    Summable fun n : ℕ =>
      poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
  have hdom : Summable fun n : ℕ => (1 / (4 * g ^ 2)) * poissonWeight (‖α‖ ^ 2) n :=
    (summable_poissonWeight (sq_nonneg ‖α‖)).mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) n)]
  have hb := sinSq_div_rabiSq_bound (Δ := Δ) hg t n
  calc poissonWeight (‖α‖ ^ 2) n * |Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2|
      ≤ poissonWeight (‖α‖ ^ 2) n * (1 / (4 * g ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (poissonWeight_nonneg (sq_nonneg ‖α‖) n)
    _ = 1 / (4 * g ^ 2) * poissonWeight (‖α‖ ^ 2) n := mul_comm _ _

theorem summable_jcG1 {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t : ℝ) :
    Summable fun n : ℕ =>
      (n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n)) := by
  have hn1 : Summable fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) n := by
    simpa using summable_poissonWeight_mul_natPow (sq_nonneg ‖α‖) 1
  have hdom : Summable fun n : ℕ => (1 / (4 * |g|)) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) :=
    hn1.mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg (sq_nonneg ‖α‖) n))]
  have hb := sin_div_rabi_bound (Δ := Δ) hg t n
  calc (n : ℝ) * poissonWeight (‖α‖ ^ 2) n * |Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n)|
      ≤ (n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (1 / (4 * |g|)) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg (sq_nonneg ‖α‖) n))
    _ = 1 / (4 * |g|) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) := mul_comm _ _

theorem summable_jcG2 {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t : ℝ) :
    Summable fun n : ℕ =>
      (n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
        (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
  have hn1 : Summable fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) n := by
    simpa using summable_poissonWeight_mul_natPow (sq_nonneg ‖α‖) 1
  have hdom : Summable fun n : ℕ => (1 / (4 * g ^ 2)) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) :=
    hn1.mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg (sq_nonneg ‖α‖) n))]
  have hb := sinSq_div_rabiSq_bound (Δ := Δ) hg t n
  calc (n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
        |Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2|
      ≤ (n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (1 / (4 * g ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg (sq_nonneg ‖α‖) n))
    _ = 1 / (4 * g ^ 2) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) := mul_comm _ _

/-- Exact post-interaction expectation `⟨σ_z⟩_t` summed over all Fock excitation manifolds (Eq. (A1)). -/
noncomputable def jcExpSigmaZ (g Δ : ℝ) (α : ℂ) (t bx by_ bz : ℝ) : ℝ :=
  -((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) 0 +
    ∑' n : ℕ, (jcBlockPopPlus g Δ α t bx by_ bz n - jcBlockPopMinus g Δ α t bx by_ bz n)

/-- Exact post-interaction mean photon number `⟨a† a⟩_t` summed over all Fock manifolds (Eq. (A5),
exact from Eq. (2.9)). -/
noncomputable def jcExpPhotonNum (g Δ : ℝ) (α : ℂ) (t bx by_ bz : ℝ) : ℝ :=
  ∑' n : ℕ,
    ((n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n +
      ((n : ℝ) + 1) * jcBlockPopMinus g Δ α t bx by_ bz n)

/-- Exact post-interaction correlator `⟨σ_z ⊗ a† a⟩_t` summed over all Fock manifolds (Eq. (A7),
exact from Eq. (2.9)). -/
noncomputable def jcExpCorrelator (g Δ : ℝ) (α : ℂ) (t bx by_ bz : ℝ) : ℝ :=
  ∑' n : ℕ,
    ((n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n -
      ((n : ℝ) + 1) * jcBlockPopMinus g Δ α t bx by_ bz n)

private lemma summable_jcBlockPopPlus {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t bx by_ bz : ℝ) :
    Summable fun n : ℕ => jcBlockPopPlus g Δ α t bx by_ bz n := by
  have hc0 := summable_poissonWeight (sq_nonneg ‖α‖)
  have hc1 : Summable fun n : ℕ => poissonWeight (‖α‖ ^ 2) (n + 1) :=
    (summable_nat_add_iff 1).mpr hc0
  have h1 : Summable fun n : ℕ =>
      ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n *
        (1 - 4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    refine Summable.of_norm_bounded (hc0.mul_left |(1 + bz) / 2|) fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    have hfl : 0 ≤ 1 - 4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 := by
      linarith [hb.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) n),
      abs_of_nonneg hfl]
    calc |(1 + bz) / 2| * poissonWeight (‖α‖ ^ 2) n *
            (1 - 4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)
        ≤ |(1 + bz) / 2| * poissonWeight (‖α‖ ^ 2) n * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hb.1])
            (mul_nonneg (abs_nonneg _) (poissonWeight_nonneg (sq_nonneg ‖α‖) n))
      _ = |(1 + bz) / 2| * poissonWeight (‖α‖ ^ 2) n := mul_one _
  have h2 : Summable fun n : ℕ =>
      ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    refine Summable.of_norm_bounded (hc1.mul_left |(1 - bz) / 2|) fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1)),
      abs_of_nonneg hb.1]
    calc |(1 - bz) / 2| * poissonWeight (‖α‖ ^ 2) (n + 1) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)
        ≤ |(1 - bz) / 2| * poissonWeight (‖α‖ ^ 2) (n + 1) * 1 :=
          mul_le_mul_of_nonneg_left hb.2
            (mul_nonneg (abs_nonneg _) (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1)))
      _ = |(1 - bz) / 2| * poissonWeight (‖α‖ ^ 2) (n + 1) := mul_one _
  have h3 : Summable fun n : ℕ =>
      2 * g * poissonWeight (‖α‖ ^ 2) n *
        (-(star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
            Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).im * bx +
          (star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
            Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).re * by_) := by
    have heq : (fun n : ℕ =>
        2 * g * poissonWeight (‖α‖ ^ 2) n *
          (-(star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
              Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).im * bx +
            (star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
              Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).re * by_)) =
        fun n : ℕ =>
          (2 * g * (α.im * bx + α.re * by_)) *
            (poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))) +
          (2 * g * Δ * (α.re * bx - α.im * by_)) *
            (poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
      ext n
      simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [heq]
    exact ((summable_jcF1 hg α t).mul_left _).add ((summable_jcF2 hg α t).mul_left _)
  exact (h1.add h2).add h3

private lemma summable_nat_mul_jcBlockPopPlus {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t bx by_ bz : ℝ) :
    Summable fun n : ℕ => (n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n := by
  have hn1 : Summable fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) n := by
    simpa using summable_poissonWeight_mul_natPow (sq_nonneg ‖α‖) 1
  have hn1_shift : Summable fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) := by
    have h0 := (summable_nat_add_iff 1).mpr hn1
    have h1 := (summable_nat_add_iff 1).mpr (summable_poissonWeight (sq_nonneg ‖α‖))
    have hsub : (fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1)) =
        fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) (n + 1) := by
      ext n; push_cast; ring
    rw [hsub]
    exact h0.sub h1
  have h1 : Summable fun n : ℕ =>
      (n : ℝ) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n *
        (1 - 4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
    refine Summable.of_norm_bounded (hn1.mul_left |(1 + bz) / 2|) fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    have hfl : 0 ≤ 1 - 4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 := by
      linarith [hb.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) n), abs_of_nonneg hfl]
    calc (n : ℝ) * (|(1 + bz) / 2| * poissonWeight (‖α‖ ^ 2) n *
            (1 - 4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2))
        ≤ (n : ℝ) * (|(1 + bz) / 2| * poissonWeight (‖α‖ ^ 2) n * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith [hb.1])
              (mul_nonneg (abs_nonneg _) (poissonWeight_nonneg (sq_nonneg ‖α‖) n)))
            (Nat.cast_nonneg n)
      _ = |(1 + bz) / 2| * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) := by ring
  have h2 : Summable fun n : ℕ =>
      (n : ℝ) * (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
    refine Summable.of_norm_bounded (hn1_shift.mul_left |(1 - bz) / 2|) fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1)), abs_of_nonneg hb.1]
    calc (n : ℝ) * (|(1 - bz) / 2| * poissonWeight (‖α‖ ^ 2) (n + 1) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2))
        ≤ (n : ℝ) * (|(1 - bz) / 2| * poissonWeight (‖α‖ ^ 2) (n + 1) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb.2
              (mul_nonneg (abs_nonneg _) (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1))))
            (Nat.cast_nonneg n)
      _ = |(1 - bz) / 2| * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1)) := by ring
  have h3 : Summable fun n : ℕ =>
      (n : ℝ) * (2 * g * poissonWeight (‖α‖ ^ 2) n *
        (-(star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
            Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).im * bx +
          (star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
            Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).re * by_)) := by
    have heq : (fun n : ℕ =>
        (n : ℝ) * (2 * g * poissonWeight (‖α‖ ^ 2) n *
          (-(star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
              Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).im * bx +
            (star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
              Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).re * by_))) =
        fun n : ℕ =>
          (2 * g * (α.im * bx + α.re * by_)) *
            ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))) +
          (2 * g * Δ * (α.re * bx - α.im * by_)) *
            ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
      ext n
      simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [heq]
    exact ((summable_jcG1 hg α t).mul_left _).add ((summable_jcG2 hg α t).mul_left _)
  have hdist : (fun n : ℕ => (n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n) =
      fun n : ℕ =>
        (n : ℝ) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n *
            (1 - 4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) +
        (n : ℝ) * (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) +
        (n : ℝ) * (2 * g * poissonWeight (‖α‖ ^ 2) n *
          (-(star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
              Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).im * bx +
            (star α * (((Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) : ℝ) : ℂ) -
              Complex.I * (((Δ * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) : ℝ) : ℂ))).re * by_)) := by
    ext n; unfold jcBlockPopPlus; ring
  rw [hdist]
  exact (h1.add h2).add h3

/-- **Exact Jaynes–Cummings excitation conservation law (from Eq. (2.9))**:
`⟨σ_z⟩_t + 2 ⟨a† a⟩_t = ⟨σ_z⟩_0 + 2 ‖α‖²` for every `g ≠ 0, Δ, α, t, bx, by, bz`.
(This also confirms the missing factor `1/2` in the printed Eq. (A5), which equated `Δ⟨a† a⟩_t`
to `-Δ⟨σ_z⟩_t` instead of `-(1/2) Δ⟨σ_z⟩_t`.) -/
theorem jc_excitation_conservation {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t bx by_ bz : ℝ) :
    jcExpSigmaZ g Δ α t bx by_ bz + 2 * jcExpPhotonNum g Δ α t bx by_ bz =
      bz + 2 * ‖α‖ ^ 2 := by
  have hc0 := summable_poissonWeight (sq_nonneg ‖α‖)
  have hc1 := (summable_nat_add_iff 1).mpr hc0
  have hnc0 : Summable fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) n := by
    simpa using summable_poissonWeight_mul_natPow (sq_nonneg ‖α‖) 1
  have hnc1 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) :=
    (summable_nat_add_iff 1).mpr hnc0
  have hp := summable_jcBlockPopPlus (Δ := Δ) hg α t bx by_ bz
  have hnp := summable_nat_mul_jcBlockPopPlus (Δ := Δ) hg α t bx by_ bz
  have htot : Summable fun n : ℕ =>
      ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
        ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) :=
    (hc0.mul_left _).add (hc1.mul_left _)
  have hntot : Summable fun n : ℕ =>
      ((n : ℝ) + 1) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
        ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1)) := by
    have hrew : (fun n : ℕ => ((n : ℝ) + 1) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
          ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1))) =
        fun n : ℕ =>
          ((1 + bz) / 2) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) +
          ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
          ((1 - bz) / 2) * (((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1)) := by
      ext n; push_cast; ring
    rw [hrew]
    exact ((hnc0.mul_left _).add (hc0.mul_left _)).add (hnc1.mul_left _)
  have hsz_sum : Summable fun n : ℕ =>
      jcBlockPopPlus g Δ α t bx by_ bz n - jcBlockPopMinus g Δ α t bx by_ bz n := by
    have hrew : (fun n : ℕ => jcBlockPopPlus g Δ α t bx by_ bz n - jcBlockPopMinus g Δ α t bx by_ bz n) =
        fun n : ℕ => 2 * jcBlockPopPlus g Δ α t bx by_ bz n -
          (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
            ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1)) := by
      ext n; unfold jcBlockPopMinus; ring
    rw [hrew]
    exact (hp.mul_left 2).sub htot
  have hph_sum : Summable fun n : ℕ =>
      (n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n +
        ((n : ℝ) + 1) * jcBlockPopMinus g Δ α t bx by_ bz n := by
    have hrew : (fun n : ℕ => (n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n +
          ((n : ℝ) + 1) * jcBlockPopMinus g Δ α t bx by_ bz n) =
        fun n : ℕ =>
          ((n : ℝ) + 1) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
            ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1)) -
          jcBlockPopPlus g Δ α t bx by_ bz n := by
      ext n; unfold jcBlockPopMinus; ring
    rw [hrew]
    exact hntot.sub hp
  unfold jcExpSigmaZ jcExpPhotonNum
  rw [← tsum_mul_left, add_assoc, ← hsz_sum.tsum_add (hph_sum.mul_left 2)]
  have hcancel : (fun n : ℕ =>
      (jcBlockPopPlus g Δ α t bx by_ bz n - jcBlockPopMinus g Δ α t bx by_ bz n) +
        2 * ((n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n +
          ((n : ℝ) + 1) * jcBlockPopMinus g Δ α t bx by_ bz n)) =
      fun n : ℕ =>
        (1 + bz) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) +
        ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
        (1 - bz) * (((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1)) -
        ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) := by
    ext n; unfold jcBlockPopMinus; push_cast; ring
  rw [hcancel]
  have hs1 := ((hnc0.mul_left (1 + bz)).add (hc0.mul_left ((1 + bz) / 2))).add (hnc1.mul_left (1 - bz))
  have hs2 := hc1.mul_left ((1 - bz) / 2)
  rw [hs1.tsum_sub hs2,
    ((hnc0.mul_left (1 + bz)).add (hc0.mul_left ((1 + bz) / 2))).tsum_add (hnc1.mul_left (1 - bz)),
    (hnc0.mul_left (1 + bz)).tsum_add (hc0.mul_left ((1 + bz) / 2))]
  simp only [tsum_mul_left]
  have hshift_c0 : ∑' n : ℕ, poissonWeight (‖α‖ ^ 2) (n + 1) = 1 - poissonWeight (‖α‖ ^ 2) 0 := by
    have h := hc0.tsum_eq_zero_add
    rw [tsum_poissonWeight] at h
    linarith
  have hshift_nc0 : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) = ‖α‖ ^ 2 := by
    have h := hnc0.tsum_eq_zero_add
    rw [tsum_nat_mul_poissonWeight (sq_nonneg ‖α‖)] at h
    simpa using h.symm
  rw [tsum_nat_mul_poissonWeight (sq_nonneg ‖α‖), tsum_poissonWeight, hshift_c0, hshift_nc0]
  ring

/-- Exact 3×3 linear transfer matrix `M_jc(g, Δ, α, t)` mapping `(⟨σ_x⟩₀, ⟨σ_y⟩₀, ⟨σ_z⟩₀)` to the
linear part of `(⟨σ_z⟩_t, ⟨a† a⟩_t, ⟨σ_z a† a⟩_t)` (Eq. (3.8), exact from Eq. (2.9)). -/
noncomputable def jcTransferMatrix (g Δ : ℝ) (α : ℂ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let S := jcSumS g Δ α t
  let T := jcSumT g Δ α t
  let flipSz := jcFlipSum g Δ t (fun n => poissonWeight (‖α‖ ^ 2) n + poissonWeight (‖α‖ ^ 2) (n + 1))
  let flipCorr := jcFlipSum g Δ t
    (fun n => (2 * (n : ℝ) + 1) * (poissonWeight (‖α‖ ^ 2) n + poissonWeight (‖α‖ ^ 2) (n + 1)))
  !![-4 * g * S.im, 4 * g * S.re, 1 - flipSz;
      2 * g * S.im, -2 * g * S.re, flipSz / 2;
     -2 * g * T.im, 2 * g * T.re, ‖α‖ ^ 2 - flipCorr / 2]

/-- Exact constant offset vector `b_jc(g, Δ, α, t)` of the affine relation Eq. (3.8). -/
noncomputable def jcOffset (g Δ : ℝ) (α : ℂ) (t : ℝ) : Fin 3 → ℝ :=
  let flipDiff := jcFlipSum g Δ t (fun n => poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) n)
  let flipCorrDiff := jcFlipSum g Δ t
    (fun n => (2 * (n : ℝ) + 1) * (poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) n))
  ![flipDiff, ‖α‖ ^ 2 - flipDiff / 2, flipCorrDiff / 2]

private lemma tsum_jcBlockPopPlus_eq {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t bx by_ bz : ℝ) :
    ∑' n : ℕ, jcBlockPopPlus g Δ α t bx by_ bz n =
      (1 + bz) / 2 +
        (1 / 2) * jcFlipSum g Δ t (fun n =>
          ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n) * 2 +
        2 * g * (-(jcSumS g Δ α t).im * bx + (jcSumS g Δ α t).re * by_) := by
  have hc0 := summable_poissonWeight (sq_nonneg ‖α‖)
  have hc1 := (summable_nat_add_iff 1).mpr hc0
  have hfl0 : Summable fun n : ℕ =>
      poissonWeight (‖α‖ ^ 2) n *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    refine Summable.of_norm_bounded hc0 fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) n) hb.1)]
    exact mul_le_of_le_one_right (poissonWeight_nonneg (sq_nonneg ‖α‖) n) hb.2
  have hfl1 : Summable fun n : ℕ =>
      poissonWeight (‖α‖ ^ 2) (n + 1) *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    refine Summable.of_norm_bounded hc1 fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1)) hb.1)]
    exact mul_le_of_le_one_right (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1)) hb.2
  have hterm : (fun n : ℕ => jcBlockPopPlus g Δ α t bx by_ bz n) =
      fun n : ℕ =>
        ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
        (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
          ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n) *
          (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) +
        ((2 * g * (α.im * bx + α.re * by_)) *
            (poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))) +
         (2 * g * Δ * (α.re * bx - α.im * by_)) *
            (poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2))) := by
    ext n
    unfold jcBlockPopPlus
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hterm]
  have hs_fl : Summable fun n : ℕ =>
      (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
        ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n) *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    have hsub : (fun n : ℕ =>
        (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
          ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n) *
          (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) =
      fun n : ℕ =>
        ((1 - bz) / 2) * (poissonWeight (‖α‖ ^ 2) (n + 1) *
          (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) -
        ((1 + bz) / 2) * (poissonWeight (‖α‖ ^ 2) n *
          (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
      ext n; ring
    rw [hsub]
    exact (hfl1.mul_left _).sub (hfl0.mul_left _)
  have hs_xy1 := (summable_jcF1 (Δ := Δ) hg α t).mul_left (2 * g * (α.im * bx + α.re * by_))
  have hs_xy2 := (summable_jcF2 (Δ := Δ) hg α t).mul_left (2 * g * Δ * (α.re * bx - α.im * by_))
  rw [((hc0.mul_left _).add hs_fl).tsum_add (hs_xy1.add hs_xy2),
    (hc0.mul_left _).tsum_add hs_fl, hs_xy1.tsum_add hs_xy2]
  simp only [tsum_mul_left, tsum_poissonWeight, mul_one]
  unfold jcFlipSum jcSumS jcF1 jcF2
  simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma tsum_nat_mul_jcBlockPopPlus_eq {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t bx by_ bz : ℝ) :
    ∑' n : ℕ, (n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n =
      ((1 + bz) / 2) * ‖α‖ ^ 2 +
        jcFlipSum g Δ t (fun n =>
          (n : ℝ) * (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n)) +
        2 * g *
          (-(star α * ((jcG1 g Δ α t : ℂ) - Complex.I * ((Δ * jcG2 g Δ α t : ℝ) : ℂ))).im * bx +
            (star α * ((jcG1 g Δ α t : ℂ) - Complex.I * ((Δ * jcG2 g Δ α t : ℝ) : ℂ))).re * by_) := by
  have hn0 : Summable fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) n := by
    simpa using summable_poissonWeight_mul_natPow (sq_nonneg ‖α‖) 1
  have hn1 : Summable fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) := by
    have h0 := (summable_nat_add_iff 1).mpr hn0
    have h1 := (summable_nat_add_iff 1).mpr (summable_poissonWeight (sq_nonneg ‖α‖))
    have hsub : (fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1)) =
        fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) (n + 1) := by
      ext n; push_cast; ring
    rw [hsub]; exact h0.sub h1
  have hfl0 : Summable fun n : ℕ =>
      (n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    refine Summable.of_norm_bounded hn0 fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    have hnn := mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg (sq_nonneg ‖α‖) n)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hb.1)]
    exact mul_le_of_le_one_right hnn hb.2
  have hfl1 : Summable fun n : ℕ =>
      (n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    refine Summable.of_norm_bounded hn1 fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    have hnn := mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hb.1)]
    exact mul_le_of_le_one_right hnn hb.2
  have hterm : (fun n : ℕ => (n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n) =
      fun n : ℕ =>
        ((1 + bz) / 2) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) +
        ((n : ℝ) * (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
          ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n)) *
          (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) +
        ((2 * g * (α.im * bx + α.re * by_)) *
            ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))) +
         (2 * g * Δ * (α.re * bx - α.im * by_)) *
            ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2))) := by
    ext n
    unfold jcBlockPopPlus
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hterm]
  have hs_fl : Summable fun n : ℕ =>
      ((n : ℝ) * (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
        ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n)) *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    have hsub : (fun n : ℕ =>
        ((n : ℝ) * (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
          ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n)) *
          (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) =
      fun n : ℕ =>
        ((1 - bz) / 2) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) *
          (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) -
        ((1 + bz) / 2) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
          (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
      ext n; ring
    rw [hsub]
    exact (hfl1.mul_left _).sub (hfl0.mul_left _)
  have hs_xy1 := (summable_jcG1 (Δ := Δ) hg α t).mul_left (2 * g * (α.im * bx + α.re * by_))
  have hs_xy2 := (summable_jcG2 (Δ := Δ) hg α t).mul_left (2 * g * Δ * (α.re * bx - α.im * by_))
  rw [((hn0.mul_left _).add hs_fl).tsum_add (hs_xy1.add hs_xy2),
    (hn0.mul_left _).tsum_add hs_fl, hs_xy1.tsum_add hs_xy2]
  simp only [tsum_mul_left, tsum_nat_mul_poissonWeight (sq_nonneg ‖α‖)]
  unfold jcFlipSum jcG1 jcG2
  simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- **Exact affine relation Eq. (3.8) of arXiv:0708.1918v1** derived from the Fock-space
Jaynes–Cummings unitary Eq. (2.9) on a coherent state `|α⟩`:
`(⟨σ_z⟩_t, ⟨a† a⟩_t, ⟨σ_z a† a⟩_t)ᵀ = M_jc(g, Δ, α, t) · (bx, by, bz)ᵀ + b_jc(g, Δ, α, t)`. -/
theorem jc_expectations_affine_eq38 {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t bx by_ bz : ℝ) :
    ![jcExpSigmaZ g Δ α t bx by_ bz,
      jcExpPhotonNum g Δ α t bx by_ bz,
      jcExpCorrelator g Δ α t bx by_ bz] =
      (jcTransferMatrix g Δ α t).mulVec ![bx, by_, bz] + jcOffset g Δ α t := by
  have hc0 := summable_poissonWeight (sq_nonneg ‖α‖)
  have hc1 := (summable_nat_add_iff 1).mpr hc0
  have hnc0 : Summable fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) n := by
    simpa using summable_poissonWeight_mul_natPow (sq_nonneg ‖α‖) 1
  have hnc1 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) :=
    (summable_nat_add_iff 1).mpr hnc0
  have hp := summable_jcBlockPopPlus (Δ := Δ) hg α t bx by_ bz
  have hnp := summable_nat_mul_jcBlockPopPlus (Δ := Δ) hg α t bx by_ bz
  have hfl0 : Summable fun n : ℕ =>
      poissonWeight (‖α‖ ^ 2) n *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    refine Summable.of_norm_bounded hc0 fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) n) hb.1)]
    exact mul_le_of_le_one_right (poissonWeight_nonneg (sq_nonneg ‖α‖) n) hb.2
  have hfl1 : Summable fun n : ℕ =>
      poissonWeight (‖α‖ ^ 2) (n + 1) *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    refine Summable.of_norm_bounded hc1 fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1)) hb.1)]
    exact mul_le_of_le_one_right (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1)) hb.2
  have hnfl0 : Summable fun n : ℕ =>
      (n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    refine Summable.of_norm_bounded hnc0 fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    have hnn := mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg (sq_nonneg ‖α‖) n)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hb.1)]
    exact mul_le_of_le_one_right hnn hb.2
  have hnfl1 : Summable fun n : ℕ =>
      (n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) *
        (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
    have hn1 : Summable fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) := by
      have hsub : (fun n : ℕ => (n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1)) =
          fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) (n + 1) := by
        ext n; push_cast; ring
      rw [hsub]; exact hnc1.sub hc1
    refine Summable.of_norm_bounded hn1 fun n => ?_
    have hb := probFlip_le_one (Δ := Δ) hg t n
    have hnn := mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg (sq_nonneg ‖α‖) (n + 1))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hb.1)]
    exact mul_le_of_le_one_right hnn hb.2
  have hshift_c0 : ∑' n : ℕ, poissonWeight (‖α‖ ^ 2) (n + 1) = 1 - poissonWeight (‖α‖ ^ 2) 0 := by
    have h := hc0.tsum_eq_zero_add
    rw [tsum_poissonWeight] at h; linarith
  have hshift_nc0 : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) = ‖α‖ ^ 2 := by
    have h := hnc0.tsum_eq_zero_add
    rw [tsum_nat_mul_poissonWeight (sq_nonneg ‖α‖)] at h; simpa using h.symm
  -- Row 0: ⟨σ_z⟩_t
  have hrow0 : jcExpSigmaZ g Δ α t bx by_ bz =
      -4 * g * (jcSumS g Δ α t).im * bx + 4 * g * (jcSumS g Δ α t).re * by_ +
        (1 - jcFlipSum g Δ t (fun n => poissonWeight (‖α‖ ^ 2) n + poissonWeight (‖α‖ ^ 2) (n + 1))) * bz +
        jcFlipSum g Δ t (fun n => poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) n) := by
    unfold jcExpSigmaZ
    have hrew : (fun n : ℕ => jcBlockPopPlus g Δ α t bx by_ bz n - jcBlockPopMinus g Δ α t bx by_ bz n) =
        fun n : ℕ => 2 * jcBlockPopPlus g Δ α t bx by_ bz n -
          (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
            ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1)) := by
      ext n; unfold jcBlockPopMinus; ring
    rw [hrew, (hp.mul_left 2).tsum_sub ((hc0.mul_left _).add (hc1.mul_left _)),
      (hc0.mul_left _).tsum_add (hc1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_poissonWeight, hshift_c0, tsum_jcBlockPopPlus_eq hg α t bx by_ bz]
    have hfl_lin :
        jcFlipSum g Δ t (fun n =>
          ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n) =
        (1 / 2) * jcFlipSum g Δ t (fun n => poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) n) -
        (bz / 2) * jcFlipSum g Δ t (fun n => poissonWeight (‖α‖ ^ 2) n + poissonWeight (‖α‖ ^ 2) (n + 1)) := by
      unfold jcFlipSum
      have hl : (fun n : ℕ =>
          (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) =
        fun n : ℕ =>
          ((1 - bz) / 2) * (poissonWeight (‖α‖ ^ 2) (n + 1) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) -
          ((1 + bz) / 2) * (poissonWeight (‖α‖ ^ 2) n *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
        ext n; ring
      have hd : (fun n : ℕ =>
          (poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) n) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) =
        fun n : ℕ =>
          poissonWeight (‖α‖ ^ 2) (n + 1) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) -
          poissonWeight (‖α‖ ^ 2) n *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
        ext n; ring
      have hs : (fun n : ℕ =>
          (poissonWeight (‖α‖ ^ 2) n + poissonWeight (‖α‖ ^ 2) (n + 1)) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) =
        fun n : ℕ =>
          poissonWeight (‖α‖ ^ 2) n *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) +
          poissonWeight (‖α‖ ^ 2) (n + 1) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2) := by
        ext n; ring
      rw [hl, hd, hs, (hfl1.mul_left _).tsum_sub (hfl0.mul_left _), hfl1.tsum_sub hfl0,
        hfl0.tsum_add hfl1, tsum_mul_left, tsum_mul_left]
      ring
    rw [hfl_lin]
    ring
  -- Row 1: ⟨a† a⟩_t follows immediately from exact excitation conservation!
  have hrow1 : jcExpPhotonNum g Δ α t bx by_ bz =
      2 * g * (jcSumS g Δ α t).im * bx + (-2 * g * (jcSumS g Δ α t).re) * by_ +
        (jcFlipSum g Δ t (fun n => poissonWeight (‖α‖ ^ 2) n + poissonWeight (‖α‖ ^ 2) (n + 1)) / 2) * bz +
        (‖α‖ ^ 2 - jcFlipSum g Δ t (fun n => poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) n) / 2) := by
    have hcons := jc_excitation_conservation (Δ := Δ) hg α t bx by_ bz
    linarith [hrow0, hcons]
  -- Row 2: ⟨σ_z a† a⟩_t
  have hrow2 : jcExpCorrelator g Δ α t bx by_ bz =
      -2 * g * (jcSumT g Δ α t).im * bx + 2 * g * (jcSumT g Δ α t).re * by_ +
        (‖α‖ ^ 2 - jcFlipSum g Δ t (fun n =>
          (2 * (n : ℝ) + 1) * (poissonWeight (‖α‖ ^ 2) n + poissonWeight (‖α‖ ^ 2) (n + 1))) / 2) * bz +
        jcFlipSum g Δ t (fun n =>
          (2 * (n : ℝ) + 1) * (poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) n)) / 2 := by
    unfold jcExpCorrelator
    have hntot : Summable fun n : ℕ =>
        ((n : ℝ) + 1) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
          ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1)) := by
      have hrew : (fun n : ℕ => ((n : ℝ) + 1) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
            ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1))) =
          fun n : ℕ =>
            ((1 + bz) / 2) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) +
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
            ((1 - bz) / 2) * (((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1)) := by
        ext n; push_cast; ring
      rw [hrew]
      exact ((hnc0.mul_left _).add (hc0.mul_left _)).add (hnc1.mul_left _)
    have hrew : (fun n : ℕ => (n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n -
          ((n : ℝ) + 1) * jcBlockPopMinus g Δ α t bx by_ bz n) =
        fun n : ℕ =>
          (2 * ((n : ℝ) * jcBlockPopPlus g Δ α t bx by_ bz n) + jcBlockPopPlus g Δ α t bx by_ bz n) -
            ((n : ℝ) + 1) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
              ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1)) := by
      ext n; unfold jcBlockPopMinus; ring
    rw [hrew, ((hnp.mul_left 2).add hp).tsum_sub hntot, (hnp.mul_left 2).tsum_add hp, tsum_mul_left]
    have hntot_val : ∑' n : ℕ, ((n : ℝ) + 1) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
          ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1)) =
        ‖α‖ ^ 2 + (1 + bz) / 2 := by
      have hrew2 : (fun n : ℕ => ((n : ℝ) + 1) * (((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
            ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1))) =
          fun n : ℕ =>
            ((1 + bz) / 2) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n) +
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n +
            ((1 - bz) / 2) * (((n + 1 : ℕ) : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1)) := by
        ext n; push_cast; ring
      rw [hrew2, ((hnc0.mul_left _).add (hc0.mul_left _)).tsum_add (hnc1.mul_left _),
        (hnc0.mul_left _).tsum_add (hc0.mul_left _)]
      simp only [tsum_mul_left, tsum_nat_mul_poissonWeight (sq_nonneg ‖α‖), tsum_poissonWeight,
        hshift_nc0]
      ring
    rw [hntot_val, tsum_nat_mul_jcBlockPopPlus_eq hg α t bx by_ bz,
      tsum_jcBlockPopPlus_eq hg α t bx by_ bz]
    have hfl_corr :
        2 * jcFlipSum g Δ t (fun n =>
          (n : ℝ) * (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n)) +
        jcFlipSum g Δ t (fun n =>
          ((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n) =
        jcFlipSum g Δ t (fun n =>
          (2 * (n : ℝ) + 1) * (poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) n)) / 2 -
        (jcFlipSum g Δ t (fun n =>
          (2 * (n : ℝ) + 1) * (poissonWeight (‖α‖ ^ 2) n + poissonWeight (‖α‖ ^ 2) (n + 1))) / 2) * bz := by
      unfold jcFlipSum
      have h1 : (fun n : ℕ =>
          ((n : ℝ) * (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n)) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) =
        fun n : ℕ =>
          ((1 - bz) / 2) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) -
          ((1 + bz) / 2) * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
        ext n; ring
      have h2 : (fun n : ℕ =>
          (((1 - bz) / 2) * poissonWeight (‖α‖ ^ 2) (n + 1) -
            ((1 + bz) / 2) * poissonWeight (‖α‖ ^ 2) n) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) =
        fun n : ℕ =>
          ((1 - bz) / 2) * (poissonWeight (‖α‖ ^ 2) (n + 1) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) -
          ((1 + bz) / 2) * (poissonWeight (‖α‖ ^ 2) n *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
        ext n; ring
      have h3 : (fun n : ℕ =>
          ((2 * (n : ℝ) + 1) * (poissonWeight (‖α‖ ^ 2) (n + 1) - poissonWeight (‖α‖ ^ 2) n)) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) =
        fun n : ℕ =>
          (2 * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) *
              (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) +
            poissonWeight (‖α‖ ^ 2) (n + 1) *
              (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) -
          (2 * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
              (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) +
            poissonWeight (‖α‖ ^ 2) n *
              (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
        ext n; ring
      have h4 : (fun n : ℕ =>
          ((2 * (n : ℝ) + 1) * (poissonWeight (‖α‖ ^ 2) n + poissonWeight (‖α‖ ^ 2) (n + 1))) *
            (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) =
        fun n : ℕ =>
          (2 * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n *
              (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) +
            poissonWeight (‖α‖ ^ 2) n *
              (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) +
          (2 * ((n : ℝ) * poissonWeight (‖α‖ ^ 2) (n + 1) *
              (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) +
            poissonWeight (‖α‖ ^ 2) (n + 1) *
              (4 * ((n : ℝ) + 1) * g ^ 2 * Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) := by
        ext n; ring
      rw [h1, h2, h3, h4,
        (hnfl1.mul_left _).tsum_sub (hnfl0.mul_left _),
        (hfl1.mul_left _).tsum_sub (hfl0.mul_left _),
        ((hnfl1.mul_left 2).add hfl1).tsum_sub ((hnfl0.mul_left 2).add hfl0),
        ((hnfl0.mul_left 2).add hfl0).tsum_add ((hnfl1.mul_left 2).add hfl1),
        (hnfl1.mul_left 2).tsum_add hfl1,
        (hnfl0.mul_left 2).tsum_add hfl0]
      simp only [tsum_mul_left]
      ring
    have hT_lin :
        2 * (-(star α * ((jcG1 g Δ α t : ℂ) - Complex.I * ((Δ * jcG2 g Δ α t : ℝ) : ℂ))).im * bx +
          (star α * ((jcG1 g Δ α t : ℂ) - Complex.I * ((Δ * jcG2 g Δ α t : ℝ) : ℂ))).re * by_) +
        (-(jcSumS g Δ α t).im * bx + (jcSumS g Δ α t).re * by_) =
        -(jcSumT g Δ α t).im * bx + (jcSumT g Δ α t).re * by_ := by
      unfold jcSumS jcSumT
      simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    linear_combination hfl_corr + 2 * g * hT_lin
  ext i
  fin_cases i
  · simp [jcTransferMatrix, jcOffset]
    linarith [hrow0]
  · simp [jcTransferMatrix, jcOffset]
    linarith [hrow1]
  · simp [jcTransferMatrix, jcOffset]
    linarith [hrow2]

/-! ## Exact Closed-Form Determinant (Eq. (3.9)), Vanishing Cases, and Small-Time Positivity -/

/-- Exact determinant factorization of the 3×3 Jaynes–Cummings transfer matrix:
`det(M_jc) = 8 Δ g² ‖α‖² (f₁ g₂ - f₂ g₁)`. -/
theorem jcTransferMatrix_det_eq_factorized (g Δ : ℝ) (α : ℂ) (t : ℝ) :
    (jcTransferMatrix g Δ α t).det =
      8 * Δ * g ^ 2 * ‖α‖ ^ 2 *
        (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) := by
  have hdet_ST : (jcTransferMatrix g Δ α t).det =
      4 * g ^ 2 * ((jcSumS g Δ α t).im * (jcSumT g Δ α t).re -
        (jcSumS g Δ α t).re * (jcSumT g Δ α t).im) := by
    simp [Matrix.det_fin_three, jcTransferMatrix]
    ring
  rw [hdet_ST]
  have hnorm : α.re ^ 2 + α.im ^ 2 = ‖α‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  unfold jcSumS jcSumT
  simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination 8 * Δ * g ^ 2 * (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) * hnorm

/-- **Exact double-sum determinant formula matching Eq. (3.9) of arXiv:0708.1918v1** (with the exact
prefactor `2 Δ g² e^{-2‖α‖²}` derived directly from Eq. (2.9); the printed prefactor `32` in Eq. (3.9)
is a constant-factor discrepancy that preserves all zeros and non-vanishing times). -/
theorem jcTransferMatrix_det_eq_double_tsum {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) (t : ℝ) :
    (jcTransferMatrix g Δ α t).det =
      2 * Δ * g ^ 2 * Real.exp (-2 * ‖α‖ ^ 2) *
        ∑' n : ℕ, ∑' m : ℕ,
          (‖α‖ ^ (2 * (n + m + 1)) / ((n.factorial : ℝ) * (m.factorial : ℝ))) *
            ((n : ℝ) - (m : ℝ)) *
            (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 * Real.sin (rabiFreq g Δ m * t) /
                (rabiFreq g Δ n ^ 2 * rabiFreq g Δ m) -
              Real.sin (rabiFreq g Δ m * t / 2) ^ 2 * Real.sin (rabiFreq g Δ n * t) /
                (rabiFreq g Δ m ^ 2 * rabiFreq g Δ n)) := by
  rw [jcTransferMatrix_det_eq_factorized]
  have hf1 := summable_jcF1 (Δ := Δ) hg α t
  have hf2 := summable_jcF2 (Δ := Δ) hg α t
  have hg1 := summable_jcG1 (Δ := Δ) hg α t
  have hg2 := summable_jcG2 (Δ := Δ) hg α t
  -- Combine the two symmetric iterated-sum expansions into the antisymmetric kernel
  have hS1 : Summable fun n : ℕ =>
      (poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))) * jcG2 g Δ α t :=
    hf1.mul_right _
  have hS2 : Summable fun n : ℕ =>
      (poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) * jcG1 g Δ α t :=
    hf2.mul_right _
  have hS1' : Summable fun n : ℕ =>
      ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) * jcF1 g Δ α t :=
    hg2.mul_right _
  have hS2' : Summable fun n : ℕ =>
      ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))) * jcF2 g Δ α t :=
    hg1.mul_right _
  have hdiff2 : 2 * (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) =
      ∑' n : ℕ, ∑' m : ℕ,
        poissonWeight (‖α‖ ^ 2) n * poissonWeight (‖α‖ ^ 2) m * ((n : ℝ) - (m : ℝ)) *
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 * Real.sin (rabiFreq g Δ m * t) /
              (2 * rabiFreq g Δ n ^ 2 * rabiFreq g Δ m) -
            Real.sin (rabiFreq g Δ m * t / 2) ^ 2 * Real.sin (rabiFreq g Δ n * t) /
              (2 * rabiFreq g Δ m ^ 2 * rabiFreq g Δ n)) := by
    have hsplit : 2 * (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) =
        (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) +
          (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) := by ring
    rw [hsplit]
    have hA : jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t =
        ∑' n : ℕ, ((poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))) * jcG2 g Δ α t -
          (poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) * jcG1 g Δ α t) := by
      rw [hS1.tsum_sub hS2, tsum_mul_right, tsum_mul_right]; rfl
    have hB : jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t =
        ∑' n : ℕ, (((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2)) * jcF1 g Δ α t -
          ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n))) * jcF2 g Δ α t) := by
      rw [hS1'.tsum_sub hS2', tsum_mul_right, tsum_mul_right]; unfold jcF1 jcF2 jcG1 jcG2; ring
    rw [congrArg₂ (· + ·) hA hB, ← (hS1.sub hS2).tsum_add (hS1'.sub hS2')]
    refine tsum_congr fun n => ?_
    unfold jcF1 jcF2 jcG1 jcG2
    have h1 := hg2.mul_left (poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n)))
    have h2 := hg1.mul_left (poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2))
    have h3 := hf1.mul_left ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2))
    have h4 := hf2.mul_left ((n : ℝ) * poissonWeight (‖α‖ ^ 2) n * (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n)))
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← h1.tsum_sub h2, ← h3.tsum_sub h4, ← (h1.sub h2).tsum_add (h3.sub h4)]
    refine tsum_congr fun m => by ring
  have hfactor :
      8 * Δ * g ^ 2 * ‖α‖ ^ 2 * (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) =
        4 * Δ * g ^ 2 * ‖α‖ ^ 2 * (2 * (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t)) := by
    ring
  rw [hfactor, hdiff2, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  unfold poissonWeight
  have hexp : Real.exp (-(‖α‖ ^ 2)) * Real.exp (-(‖α‖ ^ 2)) = Real.exp (-2 * ‖α‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : ‖α‖ ^ 2 * (‖α‖ ^ 2) ^ n * (‖α‖ ^ 2) ^ m = ‖α‖ ^ (2 * (n + m + 1)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  calc 4 * Δ * g ^ 2 * ‖α‖ ^ 2 *
          (Real.exp (-(‖α‖ ^ 2)) * ((‖α‖ ^ 2) ^ n / ↑n.factorial) *
            (Real.exp (-(‖α‖ ^ 2)) * ((‖α‖ ^ 2) ^ m / ↑m.factorial)) * (↑n - ↑m) *
            (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 * Real.sin (rabiFreq g Δ m * t) /
                (2 * rabiFreq g Δ n ^ 2 * rabiFreq g Δ m) -
              Real.sin (rabiFreq g Δ m * t / 2) ^ 2 * Real.sin (rabiFreq g Δ n * t) /
                (2 * rabiFreq g Δ m ^ 2 * rabiFreq g Δ n)))
      = 2 * Δ * g ^ 2 * (Real.exp (-(‖α‖ ^ 2)) * Real.exp (-(‖α‖ ^ 2))) *
          ((‖α‖ ^ 2 * (‖α‖ ^ 2) ^ n * (‖α‖ ^ 2) ^ m) / ((n.factorial : ℝ) * (m.factorial : ℝ))) *
          ((n : ℝ) - (m : ℝ)) *
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 * Real.sin (rabiFreq g Δ m * t) /
              (rabiFreq g Δ n ^ 2 * rabiFreq g Δ m) -
            Real.sin (rabiFreq g Δ m * t / 2) ^ 2 * Real.sin (rabiFreq g Δ n * t) /
              (rabiFreq g Δ m ^ 2 * rabiFreq g Δ n)) := by ring
    _ = _ := by rw [hexp, hpow]; ring

/-- Sec. 3 vanishing conditions: `det(M_jc) = 0` at `t = 0`, at resonance `Δ = 0`, at `g = 0`, or
for the vacuum assistant state `α = 0`. -/
theorem jcTransferMatrix_det_vanishing (g Δ : ℝ) (α : ℂ) (t : ℝ) :
    (t = 0 ∨ Δ = 0 ∨ g = 0 ∨ α = 0) → (jcTransferMatrix g Δ α t).det = 0 := by
  rintro (rfl | rfl | rfl | rfl)
  · rw [jcTransferMatrix_det_eq_factorized]
    have hf1 : jcF1 g Δ α 0 = 0 := by simp [jcF1]
    have hf2 : jcF2 g Δ α 0 = 0 := by simp [jcF2]
    rw [hf1, hf2]; ring
  · rw [jcTransferMatrix_det_eq_factorized]; ring
  · rw [jcTransferMatrix_det_eq_factorized]; ring
  · rw [jcTransferMatrix_det_eq_factorized]; simp

/-- **Exact small-time asymptotic of `det(M_jc)(t)`**:
`det(M_jc)(t) = (1 / 3) Δ g⁴ ‖α‖⁴ t⁵ + O(t⁷)` uniformly on `t ∈ [0, 1]`. -/
theorem jcTransferMatrix_det_small_t_asymptotic {g Δ : ℝ} (hg : g ≠ 0) (α : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(jcTransferMatrix g Δ α t).det - (1 / 3) * Δ * g ^ 4 * ‖α‖ ^ 4 * t ^ 5| ≤ K * t ^ 7 := by
  set a2 : ℝ := ‖α‖ ^ 2
  have ha2 : 0 ≤ a2 := sq_nonneg ‖α‖
  have hS0 : Summable fun n : ℕ => poissonWeight a2 n := summable_poissonWeight ha2
  have hS1 : Summable fun n : ℕ => (n : ℝ) * poissonWeight a2 n := by
    simpa using summable_poissonWeight_mul_natPow ha2 1
  have hS2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * poissonWeight a2 n :=
    summable_poissonWeight_mul_natPow ha2 2
  have hS3 : Summable fun n : ℕ => (n : ℝ) ^ 3 * poissonWeight a2 n :=
    summable_poissonWeight_mul_natPow ha2 3
  -- Summability of c_n Ω_n^2, n c_n Ω_n^2, c_n Ω_n^4, n c_n Ω_n^4
  have hOm2_c : Summable fun n : ℕ => poissonWeight a2 n * rabiFreq g Δ n ^ 2 := by
    have h : (fun n : ℕ => poissonWeight a2 n * rabiFreq g Δ n ^ 2) =
        fun n : ℕ => (4 * g ^ 2) * ((n : ℝ) * poissonWeight a2 n) +
          (4 * g ^ 2 + Δ ^ 2) * poissonWeight a2 n := by
      ext n; rw [rabiFreq_sq]; ring
    rw [h]; exact (hS1.mul_left _).add (hS0.mul_left _)
  have hOm2_nc : Summable fun n : ℕ => (n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 2 := by
    have h : (fun n : ℕ => (n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 2) =
        fun n : ℕ => (4 * g ^ 2) * ((n : ℝ) ^ 2 * poissonWeight a2 n) +
          (4 * g ^ 2 + Δ ^ 2) * ((n : ℝ) * poissonWeight a2 n) := by
      ext n; rw [rabiFreq_sq]; ring
    rw [h]; exact (hS2.mul_left _).add (hS1.mul_left _)
  have hOm4_c : Summable fun n : ℕ => poissonWeight a2 n * rabiFreq g Δ n ^ 4 := by
    have h : (fun n : ℕ => poissonWeight a2 n * rabiFreq g Δ n ^ 4) =
        fun n : ℕ =>
          (16 * g ^ 4) * ((n : ℝ) ^ 2 * poissonWeight a2 n) +
          (8 * g ^ 2 * (4 * g ^ 2 + Δ ^ 2)) * ((n : ℝ) * poissonWeight a2 n) +
          ((4 * g ^ 2 + Δ ^ 2) ^ 2) * poissonWeight a2 n := by
      ext n; rw [show rabiFreq g Δ n ^ 4 = (rabiFreq g Δ n ^ 2) ^ 2 by ring, rabiFreq_sq]; ring
    rw [h]; exact ((hS2.mul_left _).add (hS1.mul_left _)).add (hS0.mul_left _)
  have hOm4_nc : Summable fun n : ℕ => (n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 4 := by
    have h : (fun n : ℕ => (n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 4) =
        fun n : ℕ =>
          (16 * g ^ 4) * ((n : ℝ) ^ 3 * poissonWeight a2 n) +
          (8 * g ^ 2 * (4 * g ^ 2 + Δ ^ 2)) * ((n : ℝ) ^ 2 * poissonWeight a2 n) +
          ((4 * g ^ 2 + Δ ^ 2) ^ 2) * ((n : ℝ) * poissonWeight a2 n) := by
      ext n; rw [show rabiFreq g Δ n ^ 4 = (rabiFreq g Δ n ^ 2) ^ 2 by ring, rabiFreq_sq]; ring
    rw [h]; exact ((hS3.mul_left _).add (hS2.mul_left _)).add (hS1.mul_left _)
  -- Exact closed-form moments S2 = ∑ c_n Ω_n² and T2 = ∑ n c_n Ω_n²
  set S2 := ∑' n : ℕ, poissonWeight a2 n * rabiFreq g Δ n ^ 2
  set T2 := ∑' n : ℕ, (n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 2
  set M4c := ∑' n : ℕ, poissonWeight a2 n * rabiFreq g Δ n ^ 4
  set M4nc := ∑' n : ℕ, (n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 4
  have hS2_val : S2 = 4 * g ^ 2 * (a2 + 1) + Δ ^ 2 := by
    have h : (fun n : ℕ => poissonWeight a2 n * rabiFreq g Δ n ^ 2) =
        fun n : ℕ => (4 * g ^ 2) * ((n : ℝ) * poissonWeight a2 n) +
          (4 * g ^ 2 + Δ ^ 2) * poissonWeight a2 n := by
      ext n; rw [rabiFreq_sq]; ring
    simp only [S2, h]
    rw [(hS1.mul_left _).tsum_add (hS0.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_nat_mul_poissonWeight ha2, tsum_poissonWeight]
    ring
  have hT2_val : T2 = 4 * g ^ 2 * (a2 ^ 2 + 2 * a2) + Δ ^ 2 * a2 := by
    have h : (fun n : ℕ => (n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 2) =
        fun n : ℕ => (4 * g ^ 2) * ((n : ℝ) ^ 2 * poissonWeight a2 n) +
          (4 * g ^ 2 + Δ ^ 2) * ((n : ℝ) * poissonWeight a2 n) := by
      ext n; rw [rabiFreq_sq]; ring
    simp only [T2, h]
    rw [(hS2.mul_left _).tsum_add (hS1.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_natSq_mul_poissonWeight ha2, tsum_nat_mul_poissonWeight ha2]
    ring
  have hM4c_nn : 0 ≤ M4c := tsum_nonneg fun n => mul_nonneg (poissonWeight_nonneg ha2 n) (by positivity)
  have hM4nc_nn : 0 ≤ M4nc := tsum_nonneg fun n =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg ha2 n)) (by positivity)
  -- Error bounds for f1, f2, g1, g2 for t ≥ 0
  have hf1_err : ∀ t : ℝ, 0 ≤ t →
      |jcF1 g Δ α t - (t / 2 - t ^ 3 / 12 * S2)| ≤ (M4c / 240) * t ^ 5 := by
    intro t ht
    have hmain : t / 2 - t ^ 3 / 12 * S2 =
        ∑' n : ℕ, poissonWeight a2 n * (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2) := by
      have hrew : (fun n : ℕ => poissonWeight a2 n * (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) =
          fun n : ℕ => (t / 2) * poissonWeight a2 n -
            (t ^ 3 / 12) * (poissonWeight a2 n * rabiFreq g Δ n ^ 2) := by ext n; ring
      rw [hrew, (hS0.mul_left _).tsum_sub (hOm2_c.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_poissonWeight, mul_one]
    have hsm : Summable fun n : ℕ => poissonWeight a2 n * (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2) := by
      have hrew : (fun n : ℕ => poissonWeight a2 n * (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) =
          fun n : ℕ => (t / 2) * poissonWeight a2 n -
            (t ^ 3 / 12) * (poissonWeight a2 n * rabiFreq g Δ n ^ 2) := by ext n; ring
      rw [hrew]; exact (hS0.mul_left _).sub (hOm2_c.mul_left _)
    have hdiff : jcF1 g Δ α t - (t / 2 - t ^ 3 / 12 * S2) =
        ∑' n : ℕ, poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
            (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) := by
      rw [hmain, jcF1, ← (summable_jcF1 hg α t).tsum_sub hsm]
      refine tsum_congr fun n => by ring
    rw [hdiff]
    have hpt : ∀ n : ℕ,
        0 ≤ poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
            (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) ∧
        poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
            (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) ≤
          (t ^ 5 / 240) * (poissonWeight a2 n * rabiFreq g Δ n ^ 4) := by
      intro n
      have hOm_pos := rabiFreq_pos (Δ := Δ) hg n
      have hb := sin_taylor_bounds (mul_nonneg hOm_pos.le ht)
      have hdiv : Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
            (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2) =
          (Real.sin (rabiFreq g Δ n * t) - (rabiFreq g Δ n * t - (rabiFreq g Δ n * t) ^ 3 / 6)) /
            (2 * rabiFreq g Δ n) := by
        field_simp [hOm_pos.ne']; ring
      rw [hdiv]
      refine ⟨mul_nonneg (poissonWeight_nonneg ha2 n) (div_nonneg hb.1 (by positivity)), ?_⟩
      calc poissonWeight a2 n *
            ((Real.sin (rabiFreq g Δ n * t) -
                (rabiFreq g Δ n * t - (rabiFreq g Δ n * t) ^ 3 / 6)) / (2 * rabiFreq g Δ n))
          ≤ poissonWeight a2 n * ((rabiFreq g Δ n * t) ^ 5 / 120 / (2 * rabiFreq g Δ n)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb.2 (by positivity))
              (poissonWeight_nonneg ha2 n)
        _ = (t ^ 5 / 240) * (poissonWeight a2 n * rabiFreq g Δ n ^ 4) := by
            field_simp [hOm_pos.ne']; ring
    have hnn : 0 ≤ ∑' n : ℕ, poissonWeight a2 n *
        (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
          (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) := tsum_nonneg fun n => (hpt n).1
    rw [abs_of_nonneg hnn]
    have hle := Summable.tsum_le_tsum (fun n => (hpt n).2)
      ((summable_jcF1 hg α t).sub hsm |> fun h => by
        simpa [mul_sub] using h)
      (hOm4_c.mul_left (t ^ 5 / 240))
    rw [tsum_mul_left] at hle
    linarith
  have hf2_err : ∀ t : ℝ, 0 ≤ t →
      |jcF2 g Δ α t - (t ^ 2 / 4 - t ^ 4 / 48 * S2)| ≤ (M4c / 1440) * t ^ 6 := by
    intro t ht
    have hmain : t ^ 2 / 4 - t ^ 4 / 48 * S2 =
        ∑' n : ℕ, poissonWeight a2 n * (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2) := by
      have hrew : (fun n : ℕ => poissonWeight a2 n * (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) =
          fun n : ℕ => (t ^ 2 / 4) * poissonWeight a2 n -
            (t ^ 4 / 48) * (poissonWeight a2 n * rabiFreq g Δ n ^ 2) := by ext n; ring
      rw [hrew, (hS0.mul_left _).tsum_sub (hOm2_c.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_poissonWeight, mul_one]
    have hsm : Summable fun n : ℕ => poissonWeight a2 n * (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2) := by
      have hrew : (fun n : ℕ => poissonWeight a2 n * (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) =
          fun n : ℕ => (t ^ 2 / 4) * poissonWeight a2 n -
            (t ^ 4 / 48) * (poissonWeight a2 n * rabiFreq g Δ n ^ 2) := by ext n; ring
      rw [hrew]; exact (hS0.mul_left _).sub (hOm2_c.mul_left _)
    have hdiff : jcF2 g Δ α t - (t ^ 2 / 4 - t ^ 4 / 48 * S2) =
        ∑' n : ℕ, poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
            (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) := by
      rw [hmain, jcF2, ← (summable_jcF2 hg α t).tsum_sub hsm]
      refine tsum_congr fun n => by ring
    rw [hdiff]
    have hpt : ∀ n : ℕ,
        0 ≤ poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
            (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) ∧
        poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
            (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) ≤
          (t ^ 6 / 1440) * (poissonWeight a2 n * rabiFreq g Δ n ^ 4) := by
      intro n
      have hOm_pos := rabiFreq_pos (Δ := Δ) hg n
      have hb := sin_half_sq_taylor_bounds (mul_nonneg hOm_pos.le ht)
      have hdiv : Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
            (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2) =
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 -
              ((rabiFreq g Δ n * t) ^ 2 / 4 - (rabiFreq g Δ n * t) ^ 4 / 48)) /
            rabiFreq g Δ n ^ 2 := by
        field_simp [hOm_pos.ne']
      rw [hdiv]
      refine ⟨mul_nonneg (poissonWeight_nonneg ha2 n) (div_nonneg hb.2 (by positivity)), ?_⟩
      calc poissonWeight a2 n *
            ((Real.sin (rabiFreq g Δ n * t / 2) ^ 2 -
                ((rabiFreq g Δ n * t) ^ 2 / 4 - (rabiFreq g Δ n * t) ^ 4 / 48)) / rabiFreq g Δ n ^ 2)
          ≤ poissonWeight a2 n * ((rabiFreq g Δ n * t) ^ 6 / 1440 / rabiFreq g Δ n ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [hb.1]) (by positivity))
              (poissonWeight_nonneg ha2 n)
        _ = (t ^ 6 / 1440) * (poissonWeight a2 n * rabiFreq g Δ n ^ 4) := by
            field_simp [hOm_pos.ne']
    have hnn : 0 ≤ ∑' n : ℕ, poissonWeight a2 n *
        (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
          (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) := tsum_nonneg fun n => (hpt n).1
    rw [abs_of_nonneg hnn]
    have hle := Summable.tsum_le_tsum (fun n => (hpt n).2)
      ((summable_jcF2 hg α t).sub hsm |> fun h => by simpa [mul_sub] using h)
      (hOm4_c.mul_left (t ^ 6 / 1440))
    rw [tsum_mul_left] at hle
    linarith
  have hg1_err : ∀ t : ℝ, 0 ≤ t →
      |jcG1 g Δ α t - (t / 2 * a2 - t ^ 3 / 12 * T2)| ≤ (M4nc / 240) * t ^ 5 := by
    intro t ht
    have hmain : t / 2 * a2 - t ^ 3 / 12 * T2 =
        ∑' n : ℕ, (n : ℝ) * poissonWeight a2 n * (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2) := by
      have hrew : (fun n : ℕ => (n : ℝ) * poissonWeight a2 n * (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) =
          fun n : ℕ => (t / 2) * ((n : ℝ) * poissonWeight a2 n) -
            (t ^ 3 / 12) * ((n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 2) := by ext n; ring
      rw [hrew, (hS1.mul_left _).tsum_sub (hOm2_nc.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_nat_mul_poissonWeight ha2]
    have hsm : Summable fun n : ℕ => (n : ℝ) * poissonWeight a2 n * (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2) := by
      have hrew : (fun n : ℕ => (n : ℝ) * poissonWeight a2 n * (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) =
          fun n : ℕ => (t / 2) * ((n : ℝ) * poissonWeight a2 n) -
            (t ^ 3 / 12) * ((n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 2) := by ext n; ring
      rw [hrew]; exact (hS1.mul_left _).sub (hOm2_nc.mul_left _)
    have hdiff : jcG1 g Δ α t - (t / 2 * a2 - t ^ 3 / 12 * T2) =
        ∑' n : ℕ, (n : ℝ) * poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
            (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) := by
      rw [hmain, jcG1, ← (summable_jcG1 hg α t).tsum_sub hsm]
      refine tsum_congr fun n => by ring
    rw [hdiff]
    have hpt : ∀ n : ℕ,
        0 ≤ (n : ℝ) * poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
            (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) ∧
        (n : ℝ) * poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
            (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) ≤
          (t ^ 5 / 240) * ((n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 4) := by
      intro n
      have hOm_pos := rabiFreq_pos (Δ := Δ) hg n
      have hb := sin_taylor_bounds (mul_nonneg hOm_pos.le ht)
      have hnn := mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg ha2 n)
      have hdiv : Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
            (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2) =
          (Real.sin (rabiFreq g Δ n * t) - (rabiFreq g Δ n * t - (rabiFreq g Δ n * t) ^ 3 / 6)) /
            (2 * rabiFreq g Δ n) := by
        field_simp [hOm_pos.ne']; ring
      rw [hdiv]
      refine ⟨mul_nonneg hnn (div_nonneg hb.1 (by positivity)), ?_⟩
      calc (n : ℝ) * poissonWeight a2 n *
            ((Real.sin (rabiFreq g Δ n * t) -
                (rabiFreq g Δ n * t - (rabiFreq g Δ n * t) ^ 3 / 6)) / (2 * rabiFreq g Δ n))
          ≤ (n : ℝ) * poissonWeight a2 n * ((rabiFreq g Δ n * t) ^ 5 / 120 / (2 * rabiFreq g Δ n)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb.2 (by positivity)) hnn
        _ = (t ^ 5 / 240) * ((n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 4) := by
            field_simp [hOm_pos.ne']; ring
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) * poissonWeight a2 n *
        (Real.sin (rabiFreq g Δ n * t) / (2 * rabiFreq g Δ n) -
          (t / 2 - t ^ 3 / 12 * rabiFreq g Δ n ^ 2)) := tsum_nonneg fun n => (hpt n).1
    rw [abs_of_nonneg hnn]
    have hle := Summable.tsum_le_tsum (fun n => (hpt n).2)
      ((summable_jcG1 hg α t).sub hsm |> fun h => by simpa [mul_sub] using h)
      (hOm4_nc.mul_left (t ^ 5 / 240))
    rw [tsum_mul_left] at hle
    linarith
  have hg2_err : ∀ t : ℝ, 0 ≤ t →
      |jcG2 g Δ α t - (t ^ 2 / 4 * a2 - t ^ 4 / 48 * T2)| ≤ (M4nc / 1440) * t ^ 6 := by
    intro t ht
    have hmain : t ^ 2 / 4 * a2 - t ^ 4 / 48 * T2 =
        ∑' n : ℕ, (n : ℝ) * poissonWeight a2 n * (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2) := by
      have hrew : (fun n : ℕ => (n : ℝ) * poissonWeight a2 n * (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) =
          fun n : ℕ => (t ^ 2 / 4) * ((n : ℝ) * poissonWeight a2 n) -
            (t ^ 4 / 48) * ((n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 2) := by ext n; ring
      rw [hrew, (hS1.mul_left _).tsum_sub (hOm2_nc.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_nat_mul_poissonWeight ha2]
    have hsm : Summable fun n : ℕ => (n : ℝ) * poissonWeight a2 n * (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2) := by
      have hrew : (fun n : ℕ => (n : ℝ) * poissonWeight a2 n * (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) =
          fun n : ℕ => (t ^ 2 / 4) * ((n : ℝ) * poissonWeight a2 n) -
            (t ^ 4 / 48) * ((n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 2) := by ext n; ring
      rw [hrew]; exact (hS1.mul_left _).sub (hOm2_nc.mul_left _)
    have hdiff : jcG2 g Δ α t - (t ^ 2 / 4 * a2 - t ^ 4 / 48 * T2) =
        ∑' n : ℕ, (n : ℝ) * poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
            (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) := by
      rw [hmain, jcG2, ← (summable_jcG2 hg α t).tsum_sub hsm]
      refine tsum_congr fun n => by ring
    rw [hdiff]
    have hpt : ∀ n : ℕ,
        0 ≤ (n : ℝ) * poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
            (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) ∧
        (n : ℝ) * poissonWeight a2 n *
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
            (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) ≤
          (t ^ 6 / 1440) * ((n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 4) := by
      intro n
      have hOm_pos := rabiFreq_pos (Δ := Δ) hg n
      have hb := sin_half_sq_taylor_bounds (mul_nonneg hOm_pos.le ht)
      have hnn := mul_nonneg (Nat.cast_nonneg n) (poissonWeight_nonneg ha2 n)
      have hdiv : Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
            (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2) =
          (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 -
              ((rabiFreq g Δ n * t) ^ 2 / 4 - (rabiFreq g Δ n * t) ^ 4 / 48)) /
            rabiFreq g Δ n ^ 2 := by
        field_simp [hOm_pos.ne']
      rw [hdiv]
      refine ⟨mul_nonneg hnn (div_nonneg hb.2 (by positivity)), ?_⟩
      calc (n : ℝ) * poissonWeight a2 n *
            ((Real.sin (rabiFreq g Δ n * t / 2) ^ 2 -
                ((rabiFreq g Δ n * t) ^ 2 / 4 - (rabiFreq g Δ n * t) ^ 4 / 48)) / rabiFreq g Δ n ^ 2)
          ≤ (n : ℝ) * poissonWeight a2 n * ((rabiFreq g Δ n * t) ^ 6 / 1440 / rabiFreq g Δ n ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [hb.1]) (by positivity)) hnn
        _ = (t ^ 6 / 1440) * ((n : ℝ) * poissonWeight a2 n * rabiFreq g Δ n ^ 4) := by
            field_simp [hOm_pos.ne']
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) * poissonWeight a2 n *
        (Real.sin (rabiFreq g Δ n * t / 2) ^ 2 / rabiFreq g Δ n ^ 2 -
          (t ^ 2 / 4 - t ^ 4 / 48 * rabiFreq g Δ n ^ 2)) := tsum_nonneg fun n => (hpt n).1
    rw [abs_of_nonneg hnn]
    have hle := Summable.tsum_le_tsum (fun n => (hpt n).2)
      ((summable_jcG2 hg α t).sub hsm |> fun h => by simpa [mul_sub] using h)
      (hOm4_nc.mul_left (t ^ 6 / 1440))
    rw [tsum_mul_left] at hle
    linarith
  -- Combine into the O(t⁷) bound on f₁ g₂ - f₂ g₁
  let A1 : ℝ := 1 / 2 + |S2| / 12
  let A2 : ℝ := 1 / 4 + |S2| / 48
  let B1 : ℝ := a2 / 2 + |T2| / 12
  let B2 : ℝ := a2 / 4 + |T2| / 48
  let C : ℝ :=
      A1 * (M4nc / 1440) + (M4c / 240) * B2 + (M4c / 240) * (M4nc / 1440) +
      A2 * (M4nc / 240) + (M4c / 1440) * B1 + (M4c / 1440) * (M4nc / 240)
  refine ⟨8 * |Δ| * g ^ 2 * a2 * C, by positivity, fun t ht0 ht1 => ?_⟩
  rw [jcTransferMatrix_det_eq_factorized]
  have hlead :
      8 * Δ * g ^ 2 * a2 * (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) -
        (1 / 3) * Δ * g ^ 4 * a2 ^ 2 * t ^ 5 =
      8 * Δ * g ^ 2 * a2 *
        ((jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) -
          (g ^ 2 * a2 / 24) * t ^ 5) := by ring
  have hlead_eq :
      8 * Δ * g ^ 2 * ‖α‖ ^ 2 * (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) -
        1 / 3 * Δ * g ^ 4 * ‖α‖ ^ 4 * t ^ 5 =
      8 * Δ * g ^ 2 * a2 *
        ((jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) -
          (g ^ 2 * a2 / 24) * t ^ 5) := by
    have : ‖α‖ ^ 4 = a2 ^ 2 := by simp [a2]; ring
    rw [this]; exact hlead
  rw [hlead_eq, abs_mul]
  have hpre : |8 * Δ * g ^ 2 * a2| = 8 * |Δ| * g ^ 2 * a2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_nonneg (sq_nonneg g), abs_of_nonneg ha2]
  rw [hpre]
  suffices hcore :
      |(jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) - (g ^ 2 * a2 / 24) * t ^ 5| ≤
        C * t ^ 7 by
    calc 8 * |Δ| * g ^ 2 * a2 *
            |(jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) - (g ^ 2 * a2 / 24) * t ^ 5|
        ≤ 8 * |Δ| * g ^ 2 * a2 * (C * t ^ 7) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = 8 * |Δ| * g ^ 2 * a2 * C * t ^ 7 := by ring
  set p1 := t / 2 - t ^ 3 / 12 * S2
  set p2 := t ^ 2 / 4 - t ^ 4 / 48 * S2
  set q1 := t / 2 * a2 - t ^ 3 / 12 * T2
  set q2 := t ^ 2 / 4 * a2 - t ^ 4 / 48 * T2
  set e1 := jcF1 g Δ α t - p1
  set e2 := jcF2 g Δ α t - p2
  set d1 := jcG1 g Δ α t - q1
  set d2 := jcG2 g Δ α t - q2
  have hpoly_main : p1 * q2 - p2 * q1 = (g ^ 2 * a2 / 24) * t ^ 5 := by
    simp only [p1, p2, q1, q2]
    have hST : T2 - a2 * S2 = 4 * g ^ 2 * a2 := by rw [hS2_val, hT2_val]; ring
    linear_combination (t ^ 5 / 96) * hST
  have hdecomp :
      (jcF1 g Δ α t * jcG2 g Δ α t - jcF2 g Δ α t * jcG1 g Δ α t) - (g ^ 2 * a2 / 24) * t ^ 5 =
      (p1 * d2 + e1 * q2 + e1 * d2) - (p2 * d1 + e2 * q1 + e2 * d1) := by
    have hf1' : jcF1 g Δ α t = p1 + e1 := by simp [e1]
    have hf2' : jcF2 g Δ α t = p2 + e2 := by simp [e2]
    have hg1' : jcG1 g Δ α t = q1 + d1 := by simp [d1]
    have hg2' : jcG2 g Δ α t = q2 + d2 := by simp [d2]
    rw [hf1', hf2', hg1', hg2']
    linear_combination hpoly_main
  have ht2_le1 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
  have ht3_le : t ^ 3 ≤ t := by
    calc t ^ 3 = t * t ^ 2 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht2_le1 ht0
      _ = t := mul_one _
  have ht4_le : t ^ 4 ≤ t ^ 2 := by
    calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left ht2_le1 (sq_nonneg t)
      _ = t ^ 2 := mul_one _
  have hp1_bd : |p1| ≤ A1 * t := by
    calc |t / 2 - t ^ 3 / 12 * S2|
        ≤ |t / 2| + |t ^ 3 / 12 * S2| := abs_sub _ _
      _ = t / 2 + t ^ 3 * (|S2| / 12) := by
          rw [abs_of_nonneg (div_nonneg ht0 (by norm_num)), abs_mul,
            abs_of_nonneg (div_nonneg (pow_nonneg ht0 3) (by norm_num))]; ring
      _ ≤ t / 2 + t * (|S2| / 12) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right ht3_le
            (div_nonneg (abs_nonneg S2) (by norm_num : (0 : ℝ) ≤ 12)))
      _ = A1 * t := by simp only [A1]; ring
  have hp2_bd : |p2| ≤ A2 * t ^ 2 := by
    calc |t ^ 2 / 4 - t ^ 4 / 48 * S2|
        ≤ |t ^ 2 / 4| + |t ^ 4 / 48 * S2| := abs_sub _ _
      _ = t ^ 2 / 4 + t ^ 4 * (|S2| / 48) := by
          rw [abs_of_nonneg (div_nonneg (pow_nonneg ht0 2) (by norm_num)), abs_mul,
            abs_of_nonneg (div_nonneg (pow_nonneg ht0 4) (by norm_num))]; ring
      _ ≤ t ^ 2 / 4 + t ^ 2 * (|S2| / 48) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right ht4_le
            (div_nonneg (abs_nonneg S2) (by norm_num : (0 : ℝ) ≤ 48)))
      _ = A2 * t ^ 2 := by simp only [A2]; ring
  have hq1_bd : |q1| ≤ B1 * t := by
    calc |t / 2 * a2 - t ^ 3 / 12 * T2|
        ≤ |t / 2 * a2| + |t ^ 3 / 12 * T2| := abs_sub _ _
      _ = t * (a2 / 2) + t ^ 3 * (|T2| / 12) := by
          rw [abs_of_nonneg (mul_nonneg (div_nonneg ht0 (by norm_num)) ha2), abs_mul,
            abs_of_nonneg (div_nonneg (pow_nonneg ht0 3) (by norm_num))]; ring
      _ ≤ t * (a2 / 2) + t * (|T2| / 12) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right ht3_le
            (div_nonneg (abs_nonneg T2) (by norm_num : (0 : ℝ) ≤ 12)))
      _ = B1 * t := by simp only [B1]; ring
  have hq2_bd : |q2| ≤ B2 * t ^ 2 := by
    calc |t ^ 2 / 4 * a2 - t ^ 4 / 48 * T2|
        ≤ |t ^ 2 / 4 * a2| + |t ^ 4 / 48 * T2| := abs_sub _ _
      _ = t ^ 2 * (a2 / 4) + t ^ 4 * (|T2| / 48) := by
          rw [abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg ht0 2) (by norm_num)) ha2), abs_mul,
            abs_of_nonneg (div_nonneg (pow_nonneg ht0 4) (by norm_num))]; ring
      _ ≤ t ^ 2 * (a2 / 4) + t ^ 2 * (|T2| / 48) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right ht4_le
            (div_nonneg (abs_nonneg T2) (by norm_num : (0 : ℝ) ≤ 48)))
      _ = B2 * t ^ 2 := by simp only [B2]; ring
  have he1_bd : |e1| ≤ (M4c / 240) * t ^ 5 := hf1_err t ht0
  have he2_bd : |e2| ≤ (M4c / 1440) * t ^ 6 := hf2_err t ht0
  have hd1_bd : |d1| ≤ (M4nc / 240) * t ^ 5 := hg1_err t ht0
  have hd2_bd : |d2| ≤ (M4nc / 1440) * t ^ 6 := hg2_err t ht0
  have ht11 : t ^ 11 ≤ t ^ 7 := by
    have : t ^ 4 ≤ 1 := pow_le_one₀ ht0 ht1
    calc t ^ 11 = t ^ 7 * t ^ 4 := by ring
      _ ≤ t ^ 7 * 1 := mul_le_mul_of_nonneg_left this (pow_nonneg ht0 7)
      _ = t ^ 7 := mul_one _
  have htri2 : |p1 * d2| ≤ A1 * (M4nc / 1440) * t ^ 7 := by
    rw [abs_mul]
    calc |p1| * |d2| ≤ (A1 * t) * ((M4nc / 1440) * t ^ 6) :=
          mul_le_mul hp1_bd hd2_bd (abs_nonneg _) (by positivity)
      _ = A1 * (M4nc / 1440) * t ^ 7 := by ring
  have htri3 : |e1 * q2| ≤ (M4c / 240) * B2 * t ^ 7 := by
    rw [abs_mul]
    calc |e1| * |q2| ≤ ((M4c / 240) * t ^ 5) * (B2 * t ^ 2) :=
          mul_le_mul he1_bd hq2_bd (abs_nonneg _) (by positivity)
      _ = (M4c / 240) * B2 * t ^ 7 := by ring
  have htri4 : |e1 * d2| ≤ (M4c / 240) * (M4nc / 1440) * t ^ 7 := by
    rw [abs_mul]
    calc |e1| * |d2| ≤ ((M4c / 240) * t ^ 5) * ((M4nc / 1440) * t ^ 6) :=
          mul_le_mul he1_bd hd2_bd (abs_nonneg _) (by positivity)
      _ = (M4c / 240) * (M4nc / 1440) * t ^ 11 := by ring
      _ ≤ (M4c / 240) * (M4nc / 1440) * t ^ 7 :=
          mul_le_mul_of_nonneg_left ht11 (by positivity)
  have htri5 : |p2 * d1| ≤ A2 * (M4nc / 240) * t ^ 7 := by
    rw [abs_mul]
    calc |p2| * |d1| ≤ (A2 * t ^ 2) * ((M4nc / 240) * t ^ 5) :=
          mul_le_mul hp2_bd hd1_bd (abs_nonneg _) (by positivity)
      _ = A2 * (M4nc / 240) * t ^ 7 := by ring
  have htri6 : |e2 * q1| ≤ (M4c / 1440) * B1 * t ^ 7 := by
    rw [abs_mul]
    calc |e2| * |q1| ≤ ((M4c / 1440) * t ^ 6) * (B1 * t) :=
          mul_le_mul he2_bd hq1_bd (abs_nonneg _) (by positivity)
      _ = (M4c / 1440) * B1 * t ^ 7 := by ring
  have htri7 : |e2 * d1| ≤ (M4c / 1440) * (M4nc / 240) * t ^ 7 := by
    rw [abs_mul]
    calc |e2| * |d1| ≤ ((M4c / 1440) * t ^ 6) * ((M4nc / 240) * t ^ 5) :=
          mul_le_mul he2_bd hd1_bd (abs_nonneg _) (by positivity)
      _ = (M4c / 1440) * (M4nc / 240) * t ^ 11 := by ring
      _ ≤ (M4c / 1440) * (M4nc / 240) * t ^ 7 :=
          mul_le_mul_of_nonneg_left ht11 (by positivity)
  rw [hdecomp]
  have hsum_bd :=
    (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add htri2 htri3)) htri4))
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add htri5 htri6)) htri7)))
  calc |(p1 * d2 + e1 * q2 + e1 * d2) - (p2 * d1 + e2 * q1 + e2 * d1)|
      ≤ (A1 * (M4nc / 1440) * t ^ 7 + (M4c / 240) * B2 * t ^ 7 + (M4c / 240) * (M4nc / 1440) * t ^ 7) +
          (A2 * (M4nc / 240) * t ^ 7 + (M4c / 1440) * B1 * t ^ 7 + (M4c / 1440) * (M4nc / 240) * t ^ 7) := hsum_bd
    _ = C * t ^ 7 := by simp only [C]; ring

/-- **Main non-vanishing theorem of Sec. 3 (arXiv:0708.1918v1)**:
for EVERY nonzero coupling `g ≠ 0`, nonzero detuning `Δ ≠ 0`, and nonzero coherent-state amplitude
`α ≠ 0`, there exists an interaction time `t > 0` at which `det(M_jc(g, Δ, α, t)) ≠ 0`. -/
theorem exists_time_jcTransferMatrix_det_ne_zero {g Δ : ℝ} {α : ℂ}
    (hg : g ≠ 0) (hΔ : Δ ≠ 0) (hα : α ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (jcTransferMatrix g Δ α t).det ≠ 0 := by
  obtain ⟨K, hK, hbound⟩ := jcTransferMatrix_det_small_t_asymptotic (Δ := Δ) hg α
  set L : ℝ := (1 / 3) * |Δ| * g ^ 4 * ‖α‖ ^ 4
  have hL : 0 < L := by
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
    have hg_pos : 0 < g ^ 4 := by positivity
    positivity
  let t : ℝ := min 1 (Real.sqrt (L / (2 * (K + 1))))
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_sq : t ^ 2 ≤ L / (2 * (K + 1)) := by
    have hle : t ≤ Real.sqrt (L / (2 * (K + 1))) := min_le_right _ _
    calc t ^ 2 ≤ Real.sqrt (L / (2 * (K + 1))) ^ 2 := pow_le_pow_left₀ ht_pos.le hle 2
      _ = L / (2 * (K + 1)) := Real.sq_sqrt (by positivity)
  have hKt2 : K * t ^ 2 < L := by
    have hle : K * t ^ 2 ≤ K * (L / (2 * (K + 1))) := mul_le_mul_of_nonneg_left ht_sq hK
    have hlt : K * (L / (2 * (K + 1))) < L := by
      have hK1 : 0 < 2 * (K + 1) := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hK1]
      nlinarith
    exact lt_of_le_of_lt hle hlt
  refine ⟨t, ht_pos, fun hdet => ?_⟩
  have hbd := hbound t ht_pos.le ht_le1
  rw [hdet, zero_sub, abs_neg] at hbd
  have habs_lead : |(1 / 3) * Δ * g ^ 4 * ‖α‖ ^ 4 * t ^ 5| = L * t ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ g ^ 4),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖α‖ ^ 4),
      abs_of_nonneg (pow_nonneg ht_pos.le 5)]
  rw [habs_lead] at hbd
  have h5 : 0 < t ^ 5 := pow_pos ht_pos 5
  have hstrict : K * t ^ 7 < L * t ^ 5 := by
    calc K * t ^ 7 = (K * t ^ 2) * t ^ 5 := by ring
      _ < L * t ^ 5 := mul_lt_mul_of_pos_right hKt2 h5
  linarith

/-- **Full single-apparatus qubit tomography identifiability (Sec. 3 of arXiv:0708.1918v1)**:
for EVERY `g ≠ 0, Δ ≠ 0, α ≠ 0`, there exists an interaction time `t > 0` such that any two
unit-trace qubit density matrices `ρ, σ` producing the same complexified single-apparatus
Jaynes–Cummings commuting averages `M_jc(t) · blochVec(ρ) + b_jc(t)` are identical (`ρ = σ`). -/
theorem jc_single_apparatus_identifiable {g Δ : ℝ} {α : ℂ}
    (hg : g ≠ 0) (hΔ : Δ ≠ 0) (hα : α ≠ 0) :
    ∃ t : ℝ, 0 < t ∧
      ∀ {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}, ρ.trace = 1 → σ.trace = 1 →
        let M : Matrix (Fin 3) (Fin 3) ℂ := (jcTransferMatrix g Δ α t).map (Complex.ofReal)
        let c : Fin 3 → ℂ := fun i => (jcOffset g Δ α t i : ℂ)
        M.mulVec (blochVec ρ) + c = M.mulVec (blochVec σ) + c → ρ = σ := by
  obtain ⟨t, ht_pos, hdet⟩ := exists_time_jcTransferMatrix_det_ne_zero hg hΔ hα
  refine ⟨t, ht_pos, fun {ρ σ} hρ hσ => ?_⟩
  intro M c havg
  have hdetC : M.det ≠ 0 := by
    have hmap : M.det = ((jcTransferMatrix g Δ α t).det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom (jcTransferMatrix g Δ α t)).symm
    rw [hmap]
    exact_mod_cast hdet
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdetC)
  exact qubit_unique_of_commuting_averages M M⁻¹ hinv c hρ hσ havg

end QatlibQuantumMeasurement.Papers.SingleApp07
