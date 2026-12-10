module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.DesignMomentTail
public import QatlibQuantumMeasurement.Papers.MpoTomog24.SphericalVariance
public import QatlibQuantumMeasurement.Papers.MpoTomog24.SphericalEffects

/-! Pointwise concentration in normalized spherical-design Born scores. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

open scoped Matrix.Norms.Frobenius ComplexOrder

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty I] [Nonempty J]

/-- Born weights of a trace-one positive state under the normalized
spherical measurement form a probability mass function. -/
theorem spherical_born_law {t : ℕ} (ht : 1 ≤ t)
    (P : J → Matrix I I ℂ) (hP : ∀ k, (P k).PosSemidef) (hDesign : UniformTensorMoments t P)
    (R : Matrix I I ℂ) (hR : R.PosSemidef) (hRtr : R.trace = 1) :
    let p := fun k => born (sphericalEffect P k) R
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 := by
  dsimp only
  constructor
  · intro k
    rw [born_sphericalEffect]
    exact mul_nonneg (by positivity) (born_nonneg_of_posSemidef (P k) R (hP k) hR)
  · simp only [born]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, sum_sphericalEffect ht P hDesign,
      one_mul, hRtr, Complex.one_re]

/-- With the spherical moment identity, a fixed normalized traceless
direction has an explicit categorical upper tail. The hypotheses depend
on the coherence and design order, even when some Born weights vanish. -/
theorem spherical_born_sample_tail {m t M : ℕ} (ht : m+6 ≤ t) (hd : 2 ≤ Fintype.card I)
    (P : J → Matrix I I ℂ) (hP : ∀ k, (P k).PosSemidef) (hDesign : UniformTensorMoments t P)
    (X R : Matrix I I ℂ) (hX : X.IsHermitian) (hXtr : X.trace = 0) (hXnorm : ‖X‖ = 1)
    (hR : R.PosSemidef) (hRtr : R.trace = 1) {δ β : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1/2160)
    (hβ : 0 ≤ β) (hOrder : 2*((3*δ/2)*β) ≤ (m : ℝ)*Real.log (1/(4*(3*δ/2))))
    (hBound : ∀ k, |(Fintype.card I : ℝ) * born (P k) X| ≤ β) :
    let p := fun k => born (sphericalEffect P k) R
    let u := fun k => (Fintype.card I : ℝ) * born (P k) X
    (∑ x : Fin M → J,
      if (M : ℝ) * (δ + ∑ k, p k * u k) < ∑ j, u (x j)
      then ∏ j, p (x j) else 0) ≤ Real.exp (-(M : ℝ) * δ^2/12) := by
  dsimp only
  let p := fun k => born (sphericalEffect P k) R
  let u := fun k => (Fintype.card I : ℝ) * born (P k) X
  let S := ∑ k, p k * u k^2
  let θ := δ / (2*S)
  let θUpper := 3*δ/2
  obtain ⟨hp, hp₁⟩ := spherical_born_law (by omega) P hP hDesign R hR hRtr
  have hEven (j : ℕ) (_ : 2 ≤ j) (hj : j+1 ≤ m+6) (_ : Even j) :
      ∑ k, p k * u k^j ≤ ((j+1).factorial : ℝ) := by
    simp only [p, u, born_sphericalEffect]
    exact (le_abs_self _).trans <| spherical_born_moment_le_factorial (hj.trans ht) P
      (fun k => (hP k).1) hDesign X R hX hXtr hXnorm.le hR hRtr
  have hS : 1/3 ≤ S ∧ S ≤ 3 := by
    simpa only [S, p, u, born_sphericalEffect] using
      spherical_born_second_moment_bounds (by omega) hd P (fun k => (hP k).1)
        hDesign X R hX hXtr hXnorm hR hRtr
  have hSpos : 0 < S := lt_of_lt_of_le (by norm_num) hS.1
  have hθ : 0 < θ := div_pos hδ (by positivity)
  have hθUpper : θ ≤ θUpper := by
    apply (div_le_iff₀ (show 0 < 2*S by positivity)).2
    dsimp [θUpper]
    nlinarith only [mul_le_mul_of_nonneg_left hS.1 hδ.le]
  have hSmall : θ ≤ 1/1440 := hθUpper.trans (by dsimp [θUpper]; linarith only [hδmax])
  have hOrd : 2*(θ*β) ≤ (m : ℝ)*Real.log (1/(4*θ)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθUpper hβ) (by norm_num)).trans
      (hOrder.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact Real.log_le_log (by positivity)
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hθUpper (by norm_num)))
  have hTail := sample_tail_from_even_moments p u hp hp₁ hθ hSmall m M hOrd hBound hEven rfl hS.1
  have hTime : 2*S*θ = δ := by dsimp [θ]; field_simp
  rw [hTime] at hTail
  refine hTail.trans (Real.exp_le_exp.mpr ?_)
  have hCoeff : δ^2/12 ≤ S*θ^2 := by
    calc
      _ ≤ δ^2/(4*S) := div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith only [hS.2])
      _ = _ := by dsimp [θ]; field_simp; ring
  have h := mul_le_mul_of_nonpos_left hCoeff (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) M))
  nlinarith only [h]

end QatlibQuantumMeasurement.Papers.MpoTomog24
