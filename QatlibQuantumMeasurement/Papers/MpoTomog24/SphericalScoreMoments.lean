module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.PermutationTrace
public import QatlibQuantumMeasurement.Papers.MpoTomog24.TracePowerBounds

/-! The mixed spherical moments with one positive state and several
copies of a normalized traceless direction, Appendix D. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

open scoped Matrix.Norms.Frobenius ComplexOrder

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Each permutation term in the mixed spherical moment has magnitude
at most one for a unit traceless direction and a trace-one truth state. -/
theorem unit_direction_permutation_trace {m : ℕ} (σ : Equiv.Perm (Fin (m+1)))
    (X R : Matrix I I ℂ) (hX : X.IsHermitian) (hXtr : X.trace = 0) (hXnorm : ‖X‖ ≤ 1)
    (hR : R.PosSemidef) (hRtr : R.trace = 1) :
    ‖permutationTrace σ (Fin.cons R (fun _ => X))‖ ≤ 1 := by
  let A : Fin (m+1) → Matrix I I ℂ := Fin.cons R (fun _ => X)
  let mark : Fin (m+1) → Bool := Fin.cons true (fun _ => false)
  let S : Bool → Set (Matrix I I ℂ) :=
    fun b => if b then {Y | ∃ l r : ℕ, Y = X^l * R * X^r}
      else {Y | ∃ k : ℕ, 0 < k ∧ Y = X^k}
  apply norm_permutationTrace_le_one σ A mark S
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ∃ l r : ℕ, R = X^l * R * X^r
      exact ⟨0, 0, by simp⟩
    · change ∃ k : ℕ, 0 < k ∧ X = X^k
      exact ⟨1, by decide, (pow_one X).symm⟩
  · intro i j
    refine Fin.cases ?_ (fun _ => ?_) i
    · refine Fin.cases ?_ (fun _ => ?_) j
      · simp
      · intro _ h
        cases h
    · intro h _
      cases h
  · intro b Y
    cases b
    · change (∃ k : ℕ, 0 < k ∧ Y = X^k) → _
      rintro ⟨k, hk, rfl⟩
      exact norm_trace_power_le_one X hX hXtr hXnorm hk
    · change (∃ l r : ℕ, Y = X^l * R * X^r) → _
      rintro ⟨l, r, rfl⟩
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add]
      exact norm_trace_power_mul_state_le_one X R hX hXnorm hR hRtr (r+l)
  · intro a b
    cases a <;> cases b
    · change _ → ∀ Y, (∃ l : ℕ, 0 < l ∧ Y = X^l) →
        ∀ Z, (∃ r : ℕ, 0 < r ∧ Z = X^r) → ∃ k : ℕ, 0 < k ∧ Y * Z = X^k
      rintro _ _ ⟨l, hl, rfl⟩ _ ⟨r, hr, rfl⟩
      exact ⟨l+r, by omega, (pow_add X l r).symm⟩
    · change _ → ∀ Y, (∃ k : ℕ, 0 < k ∧ Y = X^k) →
        ∀ Z, (∃ l r : ℕ, Z = X^l * R * X^r) → ∃ i j : ℕ, Y * Z = X^i * R * X^j
      rintro _ _ ⟨k, _, rfl⟩ _ ⟨l, r, rfl⟩
      exact ⟨k+l, r, by rw [pow_add]; simp [Matrix.mul_assoc]⟩
    · change _ → ∀ Y, (∃ l r : ℕ, Y = X^l * R * X^r) →
        ∀ Z, (∃ k : ℕ, 0 < k ∧ Z = X^k) → ∃ i j : ℕ, Y * Z = X^i * R * X^j
      rintro _ _ ⟨l, r, rfl⟩ _ ⟨k, _, rfl⟩
      exact ⟨l, r+k, by rw [pow_add, Matrix.mul_assoc]⟩
    · intro h
      exact (h rfl rfl).elim

/-- The spherical moments of the normalized Born scores with true Born
weights have the permutation-sum form used in Appendix D. -/
theorem normalized_born_weighted_moment [Nonempty J] {t m : ℕ} (ht : m+1 ≤ t)
    (P : J → Matrix I I ℂ) (hP : ∀ k, (P k).IsHermitian)
    (hDesign : UniformTensorMoments t P)
    (X R : Matrix I I ℂ) (hX : X.IsHermitian) (hR : R.IsHermitian) :
    (∑ k, ((Fintype.card I : ℝ) / (Fintype.card J : ℝ) * born (P k) R) *
        ((Fintype.card I : ℝ) * born (P k) X)^m) =
      ((Fintype.card I : ℝ)^(m+1) / ((Fintype.card I).ascFactorial (m+1) : ℝ)) *
        (∑ σ : Equiv.Perm (Fin (m+1)), permutationTrace σ (Fin.cons R (fun _ => X))).re := by
  have h := mixed_born_tensor_moment (n := m+1) (by omega) ht P hP hDesign
    (Fin.cons R (fun _ => X)) (fun i => Fin.cases hR (fun _ => hX) i)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at h
  have hr := congrArg Complex.re h
  rw [Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  have hK : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = ((Fintype.card I : ℝ)^(m+1) / (Fintype.card J : ℝ)) *
        ∑ k, born (P k) R * (born (P k) X)^m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, pow_succ]
      ring
    _ = _ := by rw [hr]; field_simp

private theorem dimension_pow_le_ascFactorial (d m : ℕ) :
    d^m ≤ d.ascFactorial m := by
  calc
    _ = ∏ _ ∈ Finset.range m, d := by simp
    _ ≤ _ := by
      rw [Nat.ascFactorial_eq_prod_range]
      exact Finset.prod_le_prod (fun i _ => Nat.le_add_right _ _)

/-- For the source's trace-zero unit direction, the mixed moments of the
normalized scores are bounded in magnitude by (m+1)!, Eq. (65). -/
theorem spherical_born_moment_le_factorial [Nonempty I] [Nonempty J] {t m : ℕ} (ht : m+1 ≤ t)
    (P : J → Matrix I I ℂ) (hP : ∀ k, (P k).IsHermitian) (hDesign : UniformTensorMoments t P)
    (X R : Matrix I I ℂ) (hX : X.IsHermitian) (hXtr : X.trace = 0) (hXnorm : ‖X‖ ≤ 1)
    (hR : R.PosSemidef) (hRtr : R.trace = 1) :
    |∑ k, ((Fintype.card I : ℝ) / (Fintype.card J : ℝ) * born (P k) R) *
        ((Fintype.card I : ℝ) * born (P k) X)^m| ≤ ((m+1).factorial : ℝ) := by
  rw [normalized_born_weighted_moment ht P hP hDesign X R hX hR.1, abs_mul]
  let d := Fintype.card I
  let C : ℝ := (d : ℝ)^(m+1) / (d.ascFactorial (m+1) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₁ : C ≤ 1 := by
    dsimp [C]
    have hpos : 0 < (d.ascFactorial (m+1) : ℝ) := by
      exact_mod_cast (pow_pos (Fintype.card_pos (α := I)) (m+1)).trans_le
        (dimension_pow_le_ascFactorial d (m+1))
    exact (div_le_one hpos).2 (by exact_mod_cast dimension_pow_le_ascFactorial d (m+1))
  change |C| * |(∑ σ, permutationTrace σ (Fin.cons R (fun _ : Fin m => X))).re| ≤ _
  rw [abs_of_nonneg hC]
  have hSum : ‖∑ σ, permutationTrace σ (Fin.cons R (fun _ : Fin m => X))‖ ≤ ((m+1).factorial : ℝ) := by
    calc
      _ ≤ ∑ σ, ‖permutationTrace σ (Fin.cons R (fun _ : Fin m => X))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Equiv.Perm (Fin (m+1)), (1 : ℝ) :=
        Finset.sum_le_sum (fun σ _ => unit_direction_permutation_trace σ X R hX hXtr hXnorm hR hRtr)
      _ = _ := by simp [Fintype.card_perm]
  exact (mul_le_of_le_one_left (abs_nonneg _) hC₁).trans ((Complex.abs_re_le_norm _).trans hSum)


/-- An arbitrary traceless Hermitian direction has signed moment bounded by
the factorial times the corresponding power of its Frobenius norm. -/
theorem spherical_born_signed_moment_bound [Nonempty I] [Nonempty J] {t m : ℕ}
    (hm : 0 < m) (ht : m+1 ≤ t)
    (P : J → Matrix I I ℂ) (hP : ∀ k, (P k).IsHermitian) (hDesign : UniformTensorMoments t P)
    (X R : Matrix I I ℂ) (hX : X.IsHermitian) (hXtr : X.trace = 0) (hR : R.PosSemidef)
    (hRtr : R.trace = 1) :
    |∑ k, ((Fintype.card I : ℝ) / (Fintype.card J : ℝ) * born (P k) R) *
        ((Fintype.card I : ℝ) * born (P k) X)^m| ≤ ((m+1).factorial : ℝ) * ‖X‖^m := by
  by_cases hz : X = 0
  · simp [hz, born, hm.ne']
  let Y := ‖X‖⁻¹ • X
  have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hz
  have hY : Y.IsHermitian := hX.smul (by rfl)
  have hYtr : Y.trace = 0 := by simp [Y, Matrix.trace_smul, hXtr]
  have hYn : ‖Y‖ = 1 := by
    dsimp [Y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hRepr : X = ‖X‖ • Y := by
    dsimp [Y]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hScore (k : J) : born (P k) X = ‖X‖ * born (P k) Y := by
    change bornLinear (P k) X = ‖X‖ * bornLinear (P k) Y
    nth_rewrite 1 [hRepr]
    rw [map_smul, smul_eq_mul]
  have hsum :
      (∑ k, ((Fintype.card I : ℝ) / (Fintype.card J : ℝ) * born (P k) R) *
        ((Fintype.card I : ℝ) * born (P k) X)^m) =
      ‖X‖^m * ∑ k, ((Fintype.card I : ℝ) / (Fintype.card J : ℝ) * born (P k) R) *
        ((Fintype.card I : ℝ) * born (P k) Y)^m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hScore]
    simp only [mul_pow]
    ring
  rw [hsum, abs_mul, abs_of_nonneg (pow_nonneg hpos.le _), mul_comm ((m+1).factorial : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (spherical_born_moment_le_factorial ht P hP hDesign Y R hY hYtr hYn.le hR hRtr)
    (pow_nonneg hpos.le _)

end QatlibQuantumMeasurement.Papers.MpoTomog24
