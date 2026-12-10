module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import QatlibQuantumMeasurement.Papers.MpoTomog24.MomentBounds

/-! The general-design tail argument from finite score moments. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- The Taylor coefficients controlled by the available moments contribute
at most one half for the source's parameter range (Eq. (80)). -/
theorem short_moment_series_le_half {θ : ℝ} (hθ : 0 ≤ θ) (hθmax : θ ≤ 1/1440)
    (N : ℕ) :
    (∑ m ∈ Finset.range N, 3 * ((m+5).factorial : ℝ) / ((m+1).factorial : ℝ) * θ^(m+1)) ≤
      1/2 := by
  let f (m : ℕ) := 3 * ((m+5).factorial : ℝ) / ((m+1).factorial : ℝ) * θ^(m+1)
  have hf (m : ℕ) : 0 ≤ f m := by dsimp [f]; positivity
  have hf0 : f 0 = 360 * θ := by norm_num [f, Nat.factorial]
  have hnext (m : ℕ) : f (m+1) ≤ (1/2) * f m := by
    have hfactor : ((m+6 : ℕ) : ℝ) / ((m+2 : ℕ) : ℝ) ≤ 3 := by
      apply (div_le_iff₀ (by positivity)).2
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    have hquot : f (m+1) = θ * (((m+6 : ℕ) : ℝ) / ((m+2 : ℕ) : ℝ)) * f m := by
      change 3 * ((m+6).factorial : ℝ) / ((m+2).factorial : ℝ) * θ^(m+2) = _
      rw [Nat.factorial_succ (m+5), Nat.factorial_succ (m+1), pow_succ θ (m+1)]
      dsimp [f]
      push_cast
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      have hfac : (((m+1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm, hfac]
      ring
    rw [hquot]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hfactor hθ).trans (by linarith only [hθmax])) (hf m)
  have hgeom (m : ℕ) : f m ≤ 360 * θ * (1/2 : ℝ)^m := by
    induction m with
    | zero => simp [hf0]
    | succ m ih =>
      calc
        f (m+1) ≤ (1/2) * f m := hnext m
        _ ≤ (1/2) * (360 * θ * (1/2)^m) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hsum (k : ℕ) : (∑ m ∈ Finset.range k, f m) ≤ 720 * θ * (1 - (1/2 : ℝ)^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith only [ih, hgeom k]
  exact (hsum N).trans (by
    have h := mul_nonneg (show 0 ≤ 720 * θ by positivity) (show 0 ≤ (1/2 : ℝ)^N by positivity)
    linarith only [h, hθmax])


/-- The exponential remainder below the threshold in Eq. (81) is
controlled by the geometric bound in Eqs. (85)–(87). -/
theorem small_score_exp_remainder {x : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (hsmall : x ≤ (n : ℝ) / (4 * Real.exp 1)) :
    Real.exp x - (∑ m ∈ Finset.range n, x^m / (m.factorial : ℝ)) ≤
      2 * (1/4 : ℝ)^n := by
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have he1 : 1 ≤ Real.exp 1 := by simp
  have hratio : ‖(x : ℂ)‖ / ((n.succ : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    refine (div_le_iff₀ (by positivity)).2 (hsmall.trans ?_)
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith only [hn, he1, mul_nonneg hn (sub_nonneg.mpr he1)]
  have htail := Complex.exp_bound' hratio
  have hreal : |Real.exp x - (∑ m ∈ Finset.range n, x^m / (m.factorial : ℝ))| ≤
      x^n / (n.factorial : ℝ) * 2 := by
    simpa only [← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hx] using htail
  have hm : (n : ℝ)^n / (n.factorial : ℝ) ≤ (Real.exp 1)^n := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg (α := ℝ) n) n
  have hscale : x^n / (n.factorial : ℝ) ≤ (1/4 : ℝ)^n := by
    calc
      _ ≤ ((n : ℝ) / (4 * Real.exp 1))^n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hsmall n) (by positivity)
      _ = (1/4 : ℝ)^n * (((n : ℝ)^n / (n.factorial : ℝ)) / (Real.exp 1)^n) := by
        simp only [div_pow, mul_pow]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hm)
  linarith only [le_abs_self (Real.exp x - ∑ m ∈ Finset.range n, x^m / (m.factorial : ℝ)), hreal, hscale]


private theorem factorial_exp_ratio (m : ℕ) :
    3 * ((m+6).factorial : ℝ) * (Real.exp 1 / (m+3 : ℝ))^(m+2) ≤
      2160 * (6 : ℝ)^m := by
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hen : 0 ≤ Real.exp 1 := Real.exp_nonneg _
  induction m with
  | zero =>
    norm_num [Nat.factorial]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp 1 / 3)
      (show Real.exp 1 / 3 ≤ 1 by linarith only [he]) 2
    norm_num at h
    linarith
  | succ m ih =>
    have hden : (0 : ℝ) < (m+3 : ℝ) := by positivity
    have hden' : (0 : ℝ) < (m+4 : ℝ) := by positivity
    have hquot : Real.exp 1 / (m+4 : ℝ) ≤ Real.exp 1 / (m+3 : ℝ) :=
      div_le_div_of_nonneg_left hen hden (by linarith)
    have hfactor : (m+7 : ℝ) * (Real.exp 1 / (m+4 : ℝ)) ≤ 6 := by
      rw [← mul_div_assoc, div_le_iff₀ hden']
      have h := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ m+7 by positivity)
      linarith only [h, Nat.cast_nonneg (α := ℝ) m]
    have hp := pow_le_pow_left₀ (div_nonneg hen hden'.le) hquot (m+2)
    push_cast
    rw [show m+1+6 = m+7 by omega, show m+1+2 = m+3 by omega,
      show (m : ℝ)+1+3 = m+4 by ring]
    rw [Nat.factorial_succ (m+6), Nat.cast_mul, pow_succ _ (m+2), pow_succ 6 m]
    push_cast
    calc
      _ = ((m+7 : ℝ) * (Real.exp 1 / (m+4 : ℝ))) *
          (3 * ((m+6).factorial : ℝ) * (Real.exp 1 / (m+4 : ℝ))^(m+2)) := by ring
      _ ≤ 6 * (3 * ((m+6).factorial : ℝ) * (Real.exp 1 / (m+3 : ℝ))^(m+2)) := by
        gcongr
      _ ≤ _ := by linarith only [ih]

/-- With the source's order condition, the large-score probability bound
times the largest exponential weight is at most one quarter (Eq. (90)). -/
theorem large_score_remainder_le_quarter {θ B : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1/1440)
    (m : ℕ) (hOrder : 2*B ≤ (m : ℝ) * Real.log (1/(4*θ))) :
    3 * ((m+6).factorial : ℝ) / (((m+3 : ℝ) / (4 * Real.exp 1 * θ)) ^ (m+2)) *
      Real.exp B ≤ 1/4 := by
  let x := 4*θ
  let y := Real.sqrt x
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y^2 = x := Real.sq_sqrt hx.le
  have hymax : 6*y ≤ 1 := by
    have hxmax : x ≤ (1/6 : ℝ)^2 := by dsimp [x]; linarith only [hθmax]
    have h := Real.sqrt_le_sqrt hxmax
    rw [Real.sqrt_sq (by norm_num)] at h
    linarith only [h]
  have hlog : Real.log (1/x) = -2 * Real.log y := by
    rw [one_div, Real.log_inv, ← hy2, Real.log_pow]
    push_cast
    ring
  have hexp : Real.exp B * y^m ≤ 1 := by
    have hypos : 0 < y := Real.sqrt_pos.2 hx
    have hh : B + (m : ℝ) * Real.log y ≤ 0 := by
      change 2*B ≤ (m : ℝ) * Real.log (1/x) at hOrder
      rw [hlog] at hOrder
      linarith only [hOrder]
    rw [← Real.exp_log hypos, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr hh
  have hprod : (6*x)^m * Real.exp B ≤ 1 := by
    calc
      _ = (6*y)^m * (Real.exp B * y^m) := by rw [← hy2]; simp only [mul_pow, pow_two]; ring
      _ ≤ 1 * (Real.exp B * y^m) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hymax) (by positivity)
      _ ≤ _ := by rwa [one_mul]
  have hfactor := factorial_exp_ratio m
  calc
    _ = (3 * ((m+6).factorial : ℝ) * (Real.exp 1/(m+3 : ℝ))^(m+2)) *
        x^(m+2) * Real.exp B := by
      rw [div_eq_mul_inv (3 * ((m+6).factorial : ℝ)), ← inv_pow, inv_div,
        show 4 * Real.exp 1 * θ / (m+3 : ℝ) = Real.exp 1/(m+3 : ℝ) * x by dsimp [x]; ring,
        mul_pow]
      ring
    _ ≤ (2160 * (6:ℝ)^m) * x^(m+2) * Real.exp B := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (by positivity)) (by positivity)
    _ = 2160 * x^2 * ((6*x)^m * Real.exp B) := by
      rw [pow_add x m 2, mul_pow (6 : ℝ) x m]
      ring
    _ ≤ 2160 * x^2 := mul_le_of_le_one_right (by positivity) hprod
    _ ≤ _ := by
      have hxmax : x ≤ 1/360 := by dsimp [x]; linarith only [hθmax]
      have hh := pow_le_pow_left₀ hx.le hxmax 2
      norm_num at hh
      linarith only [hh]


/-- The first available moments and the uniform bound on the positive score
suffice to control the exponential expectation at the design-order cutoff. -/
theorem exp_of_bounded_score_le_two {J : Type*} [Fintype J] {θ β : ℝ}
    (hθ : 0 < θ) (hθmax : θ ≤ 1/1440) (m : ℕ)
    (hOrder : 2*(θ*β) ≤ (m : ℝ) * Real.log (1/(4*θ))) (q v : J → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hq₁ : ∑ k, q k = 1) (hv : ∀ k, 0 ≤ v k)
    (hβ : ∀ k, v k ≤ β)
    (hmom : ∀ i, 1 ≤ i → i ≤ m+2 →
      ∑ k, q k * v k^i ≤ 3 * ((i+4).factorial : ℝ)) :
    ∑ k, q k * Real.exp (θ*v k) ≤ 2 := by
  classical
  let cutoff := (m+3 : ℝ) / (4 * Real.exp 1 * θ)
  let P (k : J) := ∑ i ∈ Finset.range (m+3), (θ*v k)^i / (i.factorial : ℝ)
  let Q := ∑ k, if cutoff < v k then q k else 0
  have hCutoff : 0 < cutoff := by dsimp [cutoff]; positivity
  have hPoly : (∑ k, q k * P k) ≤ 1 + 1/2 := by
    simp_rw [P, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, hq₁]
    rw [add_comm 1 (1/2 : ℝ)]
    apply add_le_add_left _ 1
    refine (Finset.sum_le_sum fun i hi => ?_).trans (short_moment_series_le_half hθ.le hθmax (m+2))
    calc
      _ = (θ^(i+1) / ((i+1).factorial : ℝ)) * ∑ k, q k * v k^(i+1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow]
        ring
      _ ≤ (θ^(i+1) / ((i+1).factorial : ℝ)) * (3 * ((i+5).factorial : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hmom (i+1) (by omega) (Finset.mem_range.mp hi)
      _ = _ := by ring
  have hQ : Q * cutoff^(m+2) ≤ ∑ k, q k * v k^(m+2) := by
    rw [show Q = ∑ k, if cutoff < v k then q k else 0 from rfl, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCutoff.le hk.le _) (hq k)
    · simp only [zero_mul]
      exact mul_nonneg (hq k) (pow_nonneg (hv k) _)
  have hLarge : Q * Real.exp (θ*β) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (pow_pos hCutoff _)).2 (hQ.trans (hmom (m+2) (by omega) le_rfl)))
      (Real.exp_pos _).le).trans ?_
    exact large_score_remainder_le_quarter hθ hθmax m hOrder
  have hsmallFactor : 2 * (1/4 : ℝ)^(m+3) ≤ 1/8 := by
    have hp := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (n := m)
    rw [pow_add]
    norm_num
    linarith only [hp]
  have hrem (k : J) : Real.exp (θ*v k) - P k ≤
      1/8 + (if cutoff < v k then 1 else 0) * Real.exp (θ*β) := by
    by_cases hk : cutoff < v k
    · rw [ite_eq_left hk, one_mul]
      have hp : 0 ≤ P k := by
        dsimp [P]
        exact Finset.sum_nonneg (fun i _ => div_nonneg (pow_nonneg (mul_nonneg hθ.le (hv k)) _) (by positivity))
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hβ k) hθ.le)
      linarith only [hp, hexp]
    · rw [ite_eq_right hk, zero_mul, add_zero]
      have hs : θ * v k ≤ (m+3 : ℝ) / (4*Real.exp 1) := by
        calc
          _ ≤ θ * cutoff := mul_le_mul_of_nonneg_left (le_of_not_gt hk) hθ.le
          _ = _ := by dsimp [cutoff]; field_simp
      exact (small_score_exp_remainder (n := m+3) (mul_nonneg hθ.le (hv k))
        (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hs)).trans hsmallFactor
  have hUpper : (∑ k, q k * (Real.exp (θ*v k) - P k)) ≤ 1/8 + Q*Real.exp (θ*β) := by
    calc
      _ ≤ ∑ k, q k * (1/8 + (if cutoff < v k then 1 else 0) * Real.exp (θ*β)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrem k) (hq k)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq₁, one_mul, ← mul_assoc]
        congr 2
        exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  simp_rw [mul_sub] at hUpper
  rw [Finset.sum_sub_distrib] at hUpper
  linarith only [hUpper, hLarge, hPoly]


/-- The general-design tail bound follows for finite categorical scores
satisfying the even-moment estimates, with no lower bound on the category masses. -/
theorem sample_tail_from_even_moments {J : Type*} [Fintype J] {θ β S : ℝ}
    (p u : J → ℝ) (hp : ∀ k, 0 ≤ p k) (hp₁ : ∑ k, p k = 1)
    (hθ : 0 < θ) (hθmax : θ ≤ 1/1440) (m M : ℕ)
    (hOrder : 2*(θ*β) ≤ (m : ℝ) * Real.log (1/(4*θ)))
    (hβ : ∀ k, |u k| ≤ β)
    (hEven : ∀ i, 2 ≤ i → i+1 ≤ m+6 → Even i →
      ∑ k, p k * u k^i ≤ ((i+1).factorial : ℝ))
    (hS : S = ∑ k, p k * u k^2) (hVar : (1:ℝ)/3 ≤ S) :
    (∑ x : Fin M → J,
      if (M : ℝ) * (2*S*θ + ∑ k, p k * u k) < ∑ j, u (x j)
      then ∏ j, p (x j) else 0) ≤ Real.exp (-(M : ℝ) * S * θ^2) := by
  have hpos : 0 < S := lt_of_lt_of_le (by norm_num) hVar
  let q (k : J) := p k * u k^2 / S
  have hq (k : J) : 0 ≤ q k := div_nonneg (mul_nonneg (hp k) (sq_nonneg _)) hpos.le
  have hq₁ : ∑ k, q k = 1 := by
    simp only [q, ← Finset.sum_div, ← hS, div_self hpos.ne']
  have hqMom (i : ℕ) (_ : 1 ≤ i) (hi : i ≤ m+2) :
      ∑ k, q k * (max (u k) 0)^i ≤ 3 * ((i+4).factorial : ℝ) := by
    simpa only [q, ← hS] using
      tilted_positive_moment_le_factorial (m := i) (t := m+6) p u hp (by omega) hEven
        (hS ▸ hVar)
  have hMoment := exp_of_bounded_score_le_two hθ hθmax m hOrder q (fun k => max (u k) 0)
    hq hq₁ (fun k => le_max_right _ _) (fun k => (max_le (le_abs_self _) (abs_nonneg _)).trans (hβ k)) hqMom
  have hweight : (∑ k, p k * u k^2 * Real.exp (θ * max (u k) 0)) ≤ 2*S := by
    have h : (∑ k, q k * Real.exp (θ * max (u k) 0)) =
        (∑ k, p k * u k^2 * Real.exp (θ * max (u k) 0)) / S := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by dsimp [q]; ring
    rw [h] at hMoment
    exact (div_le_iff₀ hpos).1 hMoment
  have hratio : (2*S*θ)/(2*S) = θ := by field_simp
  have h := categorical_sample_tail p u hp hp₁ M S hS (hS ▸ hpos)
    (τ := 2*S*θ) (by positivity) (by simpa only [hratio] using hweight)
  convert h using 2
  field_simp
  ring

end QatlibQuantumMeasurement.Papers.MpoTomog24
