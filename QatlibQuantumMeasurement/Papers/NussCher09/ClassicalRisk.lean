module

public import QatlibQuantumMeasurement.Papers.NussCher09.TensorOverlap
public import QatlibQuantumMeasurement.Papers.QuantumChernoff.Scalar

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.NussCher09

open QatlibQuantumMeasurement.Papers.QuantumChernoff (min_le_rpow_mul_rpow)

universe u

variable {I : Type u}

/-- Total common mass of two product laws, twice the optimal equal-prior error. -/
noncomputable def productOverlap [Fintype I] (p q : I → ℝ) (n : ℕ) : ℝ :=
  ∑ x : CopyIndex.{u,u} I n, min (copyWeight p n x) (copyWeight q n x)

private theorem copyWeight_rpow (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (s : ℝ) (n : ℕ) (x : CopyIndex.{u,u} I n) :
    copyWeight (fun i => p i ^ (1 - s) * q i ^ s) n x =
      copyWeight p n x ^ (1 - s) * copyWeight q n x ^ s := by
  induction n with
  | zero => simp [copyWeight]
  | succ n ih =>
      change (p x.1 ^ (1 - s) * q x.1 ^ s) * copyWeight (fun i => p i ^ (1 - s) * q i ^ s) n x.2 =
        (p x.1 * copyWeight p n x.2) ^ (1 - s) * (q x.1 * copyWeight q n x.2) ^ s
      rw [ih, Real.mul_rpow (hp x.1) (copyWeight_nonneg hp n x.2),
        Real.mul_rpow (hq x.1) (copyWeight_nonneg hq n x.2)]
      ac_rfl

/-- For nonnegative finite input laws the product overlap is bounded by the
one-copy Chernoff moment to the power of the sample count. -/
theorem productOverlap_le_chernoff [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (n : ℕ) :
    productOverlap p q n ≤ (∑ i, p i ^ (1 - s) * q i ^ s) ^ n := by
  unfold productOverlap
  rw [← sum_copyWeight]
  apply Finset.sum_le_sum
  intro x _
  rw [copyWeight_rpow p q hp hq]
  have h := min_le_rpow_mul_rpow (copyWeight_nonneg hp n x) (copyWeight_nonneg hq n x)
    (sub_nonneg.mpr hs₁) (by linarith : 1 - s ≤ 1)
  rwa [show 1 - (1 - s) = s by ring] at h

/-- Disjoint one-copy supports already give zero classical risk on any positive number of copies. -/
theorem productOverlap_eq_zero_of_disjoint [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (h : ∀ i, p i = 0 ∨ q i = 0)
    (n : ℕ) : productOverlap p q (n + 1) = 0 := by
  unfold productOverlap
  apply Finset.sum_eq_zero
  intro x _
  rcases h x.1 with h | h
  · change min (p x.1 * copyWeight p n x.2) (copyWeight q (n + 1) x) = 0
    simp [h, min_eq_left (copyWeight_nonneg hq (n + 1) x)]
  · change min (copyWeight p (n + 1) x) (q x.1 * copyWeight q n x.2) = 0
    simp [h, min_eq_right (copyWeight_nonneg hp (n + 1) x)]

/-- The sum of the score of each observation in a product sample. -/
def copyScore (u : I → ℝ) : (n : ℕ) → CopyIndex.{u,u} I n → ℝ
  | 0, _ => 0
  | n + 1, x => u x.1 + copyScore u n x.2

/-- For laws with common unit support, a centered score retains zero mean under independent copies. -/
theorem sum_copyScore [Fintype I] (r u : I → ℝ) (hmass : ∑ i, r i = 1)
    (hcenter : ∑ i, r i * u i = 0) (n : ℕ) :
    (∑ x, copyWeight r n x * copyScore u n x) = 0 := by
  induction n with
  | zero => simp [copyScore]
  | succ n ih =>
      change (∑ x : I × CopyIndex.{u,u} I n, (r x.1 * copyWeight r n x.2) *
        (u x.1 + copyScore u n x.2)) = 0
      have fac (i : I) (x : CopyIndex.{u,u} I n) :
          r i * copyWeight r n x * (u i + copyScore u n x) =
            (r i * u i) * copyWeight r n x + r i * (copyWeight r n x * copyScore u n x) := by ring
      simp_rw [Fintype.sum_prod_type, fac, Finset.sum_add_distrib, ← Finset.mul_sum]
      simpa [sum_copyWeight, hmass, ih] using hcenter

/-- The second moment of the sum of independent centered finite scores is the copy count times the one-copy second moment. -/
theorem sum_copyScore_sq [Fintype I] (r u : I → ℝ) (hmass : ∑ i, r i = 1)
    (hcenter : ∑ i, r i * u i = 0) (n : ℕ) :
    (∑ x, copyWeight r n x * copyScore u n x ^ 2) =
      (n : ℝ) * ∑ i, r i * u i ^ 2 := by
  induction n with
  | zero => simp [copyScore]
  | succ n ih =>
      change (∑ x : I × CopyIndex.{u,u} I n, (r x.1 * copyWeight r n x.2) *
        (u x.1 + copyScore u n x.2) ^ 2) = _
      have fac (i : I) (x : CopyIndex.{u,u} I n) :
          r i * copyWeight r n x * (u i + copyScore u n x) ^ 2 =
            (r i * u i ^ 2) * copyWeight r n x + (2 * r i * u i) *
              (copyWeight r n x * copyScore u n x) + r i * (copyWeight r n x * copyScore u n x ^ 2) := by ring
      simp_rw [Fintype.sum_prod_type, fac, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [sum_copyWeight, hmass, sum_copyScore r u hmass hcenter n, ih, ← Finset.sum_mul,
        Nat.cast_succ, add_mul, add_comm]

/-- A finite product law puts at most `n * E[u²] / a²` mass on the event that
the sum of independent centered scores has magnitude at least `a`. -/
theorem copyScore_tail [Fintype I] (r u : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hmass : ∑ i, r i = 1) (hcenter : ∑ i, r i * u i = 0) (n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    (∑ x : CopyIndex.{u,u} I n,
      if a ≤ |copyScore u n x| then copyWeight r n x else 0) ≤
      (n : ℝ) * (∑ i, r i * u i ^ 2) / a ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ha), ← sum_copyScore_sq r u hmass hcenter n, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hrx := copyWeight_nonneg hr n x
  split_ifs with hx
  · apply mul_le_mul_of_nonneg_left _ hrx
    have h := mul_self_le_mul_self ha.le hx
    simpa only [← pow_two, sq_abs] using h
  · simp only [zero_mul]
    exact mul_nonneg hrx (sq_nonneg _)

/-- On a controlled log-likelihood band, the pointwise smaller density is at
least the tilted likelihood times a constant exponential correction. -/
private theorem min_ge_tilted {p q s δ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h₁ : s * (Real.log q - Real.log p) ≤ δ)
    (h₂ : -(1 - s) * (Real.log q - Real.log p) ≤ δ) :
    Real.exp (-δ) * (p ^ (1 - s) * q ^ s) ≤ min p q := by
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add, ← Real.exp_add]
  apply le_min
  · conv_rhs => rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr (by linarith)
  · conv_rhs => rw [← Real.exp_log hq]
    exact Real.exp_le_exp.mpr (by linarith)

private theorem copyWeight_pos (p : I → ℝ) (hp : ∀ i, 0 < p i) (n : ℕ)
    (x : CopyIndex.{u,u} I n) : 0 < copyWeight p n x := by
  induction n with
  | zero => simp [copyWeight]
  | succ n ih => exact mul_pos (hp x.1) (ih x.2)

private theorem copyScore_logLR (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (n : ℕ) (x : CopyIndex.{u,u} I n) :
    copyScore (fun i => Real.log (q i) - Real.log (p i)) n x =
      Real.log (copyWeight q n x) - Real.log (copyWeight p n x) := by
  induction n with
  | zero => simp [copyScore, copyWeight]
  | succ n ih =>
      change Real.log (q x.1) - Real.log (p x.1) +
        copyScore (fun i => Real.log (q i) - Real.log (p i)) n x.2 =
        Real.log (q x.1 * copyWeight q n x.2) - Real.log (p x.1 * copyWeight p n x.2)
      rw [Real.log_mul (hq x.1).ne' (copyWeight_pos q hq n x.2).ne',
        Real.log_mul (hp x.1).ne' (copyWeight_pos p hp n x.2).ne', ih]
      ring

/-- The total product overlap bounds the tilted mass of any controlled
log-likelihood band. The two inequalities also apply at the tilt endpoints. -/
theorem exp_mul_band_le_productOverlap [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (s δ : ℝ) (n : ℕ) :
    let u := fun i => Real.log (q i) - Real.log (p i)
    let tilted := fun i => p i ^ (1 - s) * q i ^ s
    Real.exp (-δ) * (∑ x : CopyIndex.{u,u} I n,
      if s * copyScore u n x ≤ δ ∧ -(1 - s) * copyScore u n x ≤ δ then
        copyWeight tilted n x else 0) ≤ productOverlap p q n := by
  intro u tilted
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h
  · change Real.exp (-δ) * copyWeight (fun i => p i ^ (1 - s) * q i ^ s) n x ≤ _
    rw [copyWeight_rpow p q (fun i => (hp i).le) (fun i => (hq i).le)]
    change s * copyScore (fun i => Real.log (q i) - Real.log (p i)) n x ≤ δ ∧ _ at h
    rw [copyScore_logLR p q hp hq n x] at h
    exact min_ge_tilted (copyWeight_pos p hp n x) (copyWeight_pos q hq n x) h.1 h.2
  · simp only [mul_zero]
    exact le_min (copyWeight_pos p hp n x).le (copyWeight_pos q hq n x).le

private theorem copyWeight_scale (p : I → ℝ) (c : ℝ) (n : ℕ) (x : CopyIndex.{u,u} I n) :
    copyWeight (fun i => c * p i) n x = c ^ n * copyWeight p n x := by
  induction n with
  | zero => simp [copyWeight]
  | succ n ih =>
      change (c * p x.1) * copyWeight (fun i => c * p i) n x.2 =
        c ^ (n + 1) * (p x.1 * copyWeight p n x.2)
      rw [ih, pow_succ]
      ring

private theorem copyScore_centered (l : I → ℝ) (m : ℝ) (n : ℕ) (x : CopyIndex.{u,u} I n) :
    copyScore (fun i => l i - m) n x = copyScore l n x - (n : ℝ) * m := by
  induction n with
  | zero => simp [copyScore]
  | succ n ih =>
      change l x.1 - m + copyScore (fun i => l i - m) n x.2 =
        l x.1 + copyScore l n x.2 - ((n + 1 : ℕ) : ℝ) * m
      rw [ih, Nat.cast_succ]
      ring

/-- A tilted law of mass one gives a finite product-risk lower bound when the
log-likelihood mean has the minimizer's two sign conditions. A strictly
positive alphabet suffices here because the argument is applied after
restricting to the common support. -/
theorem productOverlap_ge_tilted [Fintype I] (p q r : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 ≤ r i)
    (hmass : ∑ i, r i = 1) {s M a : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hM : 0 ≤ M) (ha : 0 < a) (hTilt : ∀ i, M * r i = p i ^ (1 - s) * q i ^ s)
    (n : ℕ) :
    let u := fun i => Real.log (q i) - Real.log (p i)
    let m := ∑ i, r i * u i
    let v := ∑ i, r i * (u i - m) ^ 2
    s * m ≤ 0 → -(1 - s) * m ≤ 0 →
      Real.exp (-a) * M ^ n * (1 - (n : ℝ) * v / a ^ 2) ≤ productOverlap p q n := by
  intro u m v hsM h1sM
  classical
  let z := fun i => u i - m
  have hz : ∑ i, r i * z i = 0 := by
    simp only [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul, m, sub_self]
  let good := fun x : CopyIndex.{u,u} I n => |copyScore z n x| < a
  let band := fun x : CopyIndex.{u,u} I n =>
    s * copyScore u n x ≤ a ∧ -(1 - s) * copyScore u n x ≤ a
  have hgood (x) (hx : good x) : band x := by
    have he := copyScore_centered u m n x
    have hpos := (abs_lt.mp hx).2
    have hneg := (abs_lt.mp hx).1
    have hb : s * copyScore z n x ≤ a := by
      calc s * copyScore z n x ≤ s * a := mul_le_mul_of_nonneg_left hpos.le hs₀
           _ ≤ a := by nlinarith
    have hc : -(1 - s) * copyScore z n x ≤ a := by
      calc -(1 - s) * copyScore z n x = (1 - s) * (-copyScore z n x) := by ring
           _ ≤ (1 - s) * a := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
           _ ≤ a := by nlinarith
    have hn₁ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) hsM
    have hn₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h1sM
    have he' : copyScore u n x = copyScore z n x + (n : ℝ) * m := by linarith
    constructor <;> rw [he'] <;> nlinarith
  have htail := copyScore_tail r z hr hmass hz n ha
  have hnorm : ∑ x : CopyIndex.{u,u} I n, copyWeight r n x = 1 := by
    rw [sum_copyWeight, hmass, one_pow]
  have hpartition : (∑ x : CopyIndex.{u,u} I n, if good x then copyWeight r n x else 0) +
      (∑ x : CopyIndex.{u,u} I n, if a ≤ |copyScore z n x| then copyWeight r n x else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hnorm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : good x
    · simp [hx, not_le.mpr (show |copyScore z n x| < a from hx)]
    · have hnx : a ≤ |copyScore z n x| := le_of_not_gt hx
      simp [hx, hnx]
  have hmassGood : 1 - (n : ℝ) * v / a ^ 2 ≤
      ∑ x : CopyIndex.{u,u} I n, if good x then copyWeight r n x else 0 := by
    change _ ≤ _ at htail
    linarith [hpartition, (show (n : ℝ) * v / a ^ 2 = _ by rfl)]
  have hmassBand : (∑ x : CopyIndex.{u,u} I n, if good x then copyWeight r n x else 0) ≤
      ∑ x : CopyIndex.{u,u} I n, if band x then copyWeight r n x else 0 := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : good x
    · simp [hx, hgood x hx]
    · simp only [hx, ite_false]
      exact ite_nonneg (copyWeight_nonneg hr n x) le_rfl
  calc
    _ ≤ Real.exp (-a) * M ^ n *
        (∑ x : CopyIndex.{u,u} I n, if band x then copyWeight r n x else 0) :=
      mul_le_mul_of_nonneg_left (hmassGood.trans hmassBand) (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hM _))
    _ ≤ _ := by
      have h := exp_mul_band_le_productOverlap p q hp hq s a n
      dsimp only at h
      rw [mul_assoc, Finset.mul_sum]
      have hrw (x : CopyIndex.{u,u} I n) :
          M ^ n * (if band x then copyWeight r n x else 0) =
            if band x then copyWeight (fun i => p i ^ (1 - s) * q i ^ s) n x else 0 := by
        split_ifs
        · rw [← copyWeight_scale r M]
          congr 1
          exact funext hTilt
        · simp
      simp_rw [hrw]
      exact h

variable [Fintype I]

/-- Equal-prior error of a randomized test on the classical product outcomes. -/
noncomputable def classicalTestRisk (p q : I → ℝ) (n : ℕ)
    (t : CopyIndex.{u,u} I n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, (copyWeight p n x * t x + copyWeight q n x * (1 - t x))

/-- The half-overlap formula realizes the least risk over the classical
randomized tests, including ties and zero-mass outcomes. -/
theorem classical_risk_isLeast (p q : I → ℝ) (n : ℕ) :
    IsLeast {r | ∃ t : CopyIndex.{u,u} I n → ℝ, (∀ x, t x ∈ Set.Icc (0 : ℝ) 1) ∧
      classicalTestRisk p q n t = r} (productOverlap p q n / 2) := by
  let t := fun x : CopyIndex.{u,u} I n =>
    if copyWeight p n x ≤ copyWeight q n x then (1 : ℝ) else 0
  constructor
  · refine ⟨t, ?_, ?_⟩
    · intro x
      dsimp [t]
      split <;> simp
    · have ht (x : CopyIndex.{u,u} I n) : copyWeight p n x * t x +
          copyWeight q n x * (1 - t x) = min (copyWeight p n x) (copyWeight q n x) := by
        dsimp [t]
        split_ifs with h
        · simp [min_eq_left h]
        · simp [min_eq_right (le_of_not_ge h)]
      unfold classicalTestRisk productOverlap
      simp only [ht]
      ring
  · rintro _ ⟨test, htest, rfl⟩
    have point (x : CopyIndex.{u,u} I n) : min (copyWeight p n x) (copyWeight q n x) ≤
        copyWeight p n x * test x + copyWeight q n x * (1 - test x) := by
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left (copyWeight p n x) (copyWeight q n x)) (htest x).1
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right (copyWeight p n x) (copyWeight q n x))
        (sub_nonneg.mpr (htest x).2)
      linarith [h₁, h₂]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
    unfold classicalTestRisk productOverlap
    linarith

end QatlibQuantumMeasurement.Papers.NussCher09
