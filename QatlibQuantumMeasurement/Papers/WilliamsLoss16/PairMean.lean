module

public import QatlibQuantumMeasurement.Papers.WilliamsLoss16.Marginal

@[expose] public section

set_option autoImplicit false

/-!
# Conditional emitted-pair mean

The fixed-parameter count factor in Eq. (32) of arXiv:1610.03714v1.
The likelihood is summed over the missing count at the supplied detector
settings and source probabilities.
-/

namespace QatlibQuantumMeasurement.Papers.WilliamsLoss16

private theorem mulChoose (m k : ℕ) :
    (m : ℝ) * ((m + k).choose k : ℝ) =
      ((k : ℝ) + 1) * ((m + k).choose (k + 1) : ℝ) := by
  have h := Nat.choose_succ_right_eq (m + k) k
  rw [Nat.add_sub_cancel] at h
  exact_mod_cast (by simpa only [mul_comm] using h.symm :
    m * (m + k).choose k = (k + 1) * (m + k).choose (k + 1))

/-- The first missing-count moment of the unnormalized binomial weights.
The zero term vanishes and the remaining series starts at order one. -/
theorem missCountSum (k : ℕ) {g : ℝ} (hg : ‖g‖ < 1) :
    HasSum (fun m : ℕ => (m : ℝ) * ((m + k).choose k : ℝ) * g ^ m)
      (((k : ℝ) + 1) * g / (1 - g) ^ (k + 2)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (k + 1) hg).mul_left
    (((k : ℝ) + 1) * g)
  simp only [mul_one_div] at h
  convert h using 1
  funext m
  rw [mulChoose, Nat.add_right_comm m 1 k, pow_succ]
  ring_nf

/-- The emitted count is the visible count plus the missing count. Its
unnormalized first moment combines the base and missing-count series. -/
theorem pairCountSum (k : ℕ) {g : ℝ} (hg : ‖g‖ < 1) :
    HasSum (fun m : ℕ => ((m + k : ℕ) : ℝ) * ((m + k).choose k : ℝ) * g ^ m)
      (((k : ℝ) + g) / (1 - g) ^ (k + 2)) := by
  have h := ((hasSum_choose_mul_geometric_of_norm_lt_one k hg).mul_left (k : ℝ)).add
    (missCountSum k hg)
  have hg1 : g < 1 := (abs_lt.mp (by simpa [Real.norm_eq_abs] using hg)).2
  have hne : 1 - g ≠ 0 := (sub_pos.mpr hg1).ne'
  convert h using 1
  · funext m
    push_cast
    ring
  · rw [pow_succ (1 - g) (k + 1)]
    field_simp
    ring

/-- In Eq. (32) the mean emitted-pair count conditional on the recorded
counts and fixed parameters is the normalized likelihood moment. The
observed likelihood product must be positive. -/
theorem pairCountMean {p : Bool × Bool → ℝ} {a b : Bool → ℝ} (c : Visible → ℕ)
    (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (hmiss : obsMass p a b (none, none) < 1)
    (hseen : 0 < seenProd p a b c) :
    let g := obsMass p a b (none, none)
    (∑' m : ℕ, ((m + seenCount c : ℕ) : ℝ) * knownLike p a b c m) /
      (∑' m : ℕ, knownLike p a b c m) = ((seenCount c : ℝ) + g) / (1 - g) := by
  let k := seenCount c
  let g := obsMass p a b (none, none)
  let a₀ := (k.factorial : ℝ) / (seenFacts c : ℝ) * seenProd p a b c
  change (∑' m : ℕ, ((m + k : ℕ) : ℝ) * knownLike p a b c m) /
    (∑' m : ℕ, knownLike p a b c m) = ((k : ℝ) + g) / (1 - g)
  have hg : ‖g‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (obsMassNN hp ha hb _)]
  have hden : 1 - g ≠ 0 := (sub_pos.mpr hmiss).ne'
  have hk : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hf : (0 : ℝ) < seenFacts c := Nat.cast_pos.mpr
    (Finset.prod_pos fun o _ => Nat.factorial_pos (c o))
  have ha₀ : 0 < a₀ := mul_pos (div_pos hk hf) hseen
  have hnum : HasSum (fun m : ℕ => ((m + k : ℕ) : ℝ) * knownLike p a b c m)
      (a₀ * (((k : ℝ) + g) / (1 - g) ^ (k + 2))) := by
    convert (pairCountSum k hg).mul_left a₀ using 1
    funext m
    rw [knownFactor]
    change _ * (a₀ * _ * g ^ m) = _
    ring
  have hmass := lossMarginal c hp ha hb hmiss
  rw [hnum.tsum_eq, hmass.tsum_eq]
  change a₀ * (((k : ℝ) + g) / (1 - g) ^ (k + 2)) /
    (a₀ / (1 - g) ^ (k + 1)) = ((k : ℝ) + g) / (1 - g)
  rw [pow_succ (1 - g) (k + 1)]
  field_simp [ha₀.ne', hden]

end QatlibQuantumMeasurement.Papers.WilliamsLoss16
