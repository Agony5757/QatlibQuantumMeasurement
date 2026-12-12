module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.DerkaFinite97

open Matrix
open scoped ComplexOrder ComplexConjugate

/-- Computational coordinates of a spin-1/2 state. -/
abbrev Spinor := Fin 2 → ℂ

/-- Excitation-number coordinates on the symmetric N-qubit sector. -/
noncomputable def symmetricKet (N : ℕ) (v : Spinor) (k : Fin (N + 1)) : ℂ :=
  (Real.sqrt (N.choose k) : ℂ) * v 0 ^ (N - k) * v 1 ^ (k : ℕ)

/-- The symmetric coordinates represent the N-fold identical-state
inner product. -/
theorem symmetric_overlap (N : ℕ) (v u : Spinor) :
    star (symmetricKet N v) ⬝ᵥ symmetricKet N u = (star v ⬝ᵥ u) ^ N := by
  simp only [symmetricKet, dotProduct, Fin.sum_univ_two, Pi.star_apply]
  change (∑ k : Fin (N + 1), conj ((Real.sqrt (N.choose k) : ℂ) * v 0 ^ (N - k) * v 1 ^ (k : ℕ)) *
    ((Real.sqrt (N.choose k) : ℂ) * u 0 ^ (N - k) * u 1 ^ (k : ℕ))) =
    (conj (v 0) * u 0 + conj (v 1) * u 1) ^ N
  rw [add_comm (conj (v 0) * u 0), add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  have hsq : (Real.sqrt (N.choose k) : ℂ) ^ 2 = (N.choose k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  rw [mul_pow, mul_pow, ← hsq]
  ring

/-- The N+1 equally spaced azimuths have primitive root exp(2πi/(N+1)). -/
noncomputable def azimuthRoot (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N + 1 : ℕ))

private theorem azimuth_primitive (N : ℕ) : IsPrimitiveRoot (azimuthRoot N) (N + 1) :=
  Complex.isPrimitiveRoot_exp (N + 1) (Nat.succ_ne_zero _)

private theorem azimuth_norm (N : ℕ) : Complex.normSq (azimuthRoot N) = 1 := by
  have he : 2 * (Real.pi : ℂ) * Complex.I / ((N + 1 : ℕ) : ℂ) =
      ((2 * Real.pi / (N + 1 : ℕ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [azimuthRoot, he, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- A single rotated guess at polar angle θ and azimuth 2πs/(N+1). -/
noncomputable def guess (N : ℕ) (θ : ℝ) (s : Fin (N + 1)) : Spinor :=
  ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ) * azimuthRoot N ^ (s : ℕ)]

/-- Each angular guess is a normalized qubit. -/
theorem guess_normalized (N : ℕ) (θ : ℝ) (s : Fin (N + 1)) : star (guess N θ s) ⬝ᵥ guess N θ s = 1 := by
  simp only [guess, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change conj (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
    conj ((Real.sin (θ / 2) : ℂ) * azimuthRoot N ^ (s : ℕ)) *
      ((Real.sin (θ / 2) : ℂ) * azimuthRoot N ^ (s : ℕ)) = 1
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, map_mul, map_pow,
    azimuth_norm, one_pow, mul_one, Complex.normSq_ofReal, Complex.normSq_ofReal, ← Complex.ofReal_add]
  exact_mod_cast (by simpa [pow_two] using Real.cos_sq_add_sin_sq (θ / 2) :
    Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1)

/-- The real polar amplitudes of the symmetric product state. -/
noncomputable def polarAmplitude (N : ℕ) (θ : ℝ) (k : Fin (N + 1)) : ℂ :=
  ((Real.sqrt (N.choose k) * Real.cos (θ / 2) ^ (N - k) * Real.sin (θ / 2) ^ (k : ℕ) : ℝ) : ℂ)

private theorem symmetric_guess (N : ℕ) (θ : ℝ) (s k : Fin (N + 1)) :
    symmetricKet N (guess N θ s) k = polarAmplitude N θ k * (azimuthRoot N ^ (k : ℕ)) ^ (s : ℕ) := by
  simp [symmetricKet, guess, polarAmplitude, mul_pow, pow_right_comm, mul_assoc]

private theorem azimuth_conj_mul (N k : ℕ) : conj (azimuthRoot N ^ k) * azimuthRoot N ^ k = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, map_pow, azimuth_norm, one_pow, Complex.ofReal_one]

/-- Exact discrete Fourier orthogonality of the N+1 azimuths on the
allowed excitation-number differences. -/
theorem azimuth_sum (N : ℕ) (k l : Fin (N + 1)) :
    ∑ s : Fin (N + 1), (azimuthRoot N ^ (k : ℕ) * conj (azimuthRoot N ^ (l : ℕ))) ^ (s : ℕ) =
      if k = l then ((N + 1 : ℕ) : ℂ) else 0 := by
  let q := azimuthRoot N
  let z := q ^ (k : ℕ) * conj (q ^ (l : ℕ))
  change (∑ s : Fin (N + 1), z ^ (s : ℕ)) = _
  by_cases hkl : k = l
  · subst l
    have hz : z = 1 := by rw [show z = q ^ (k : ℕ) * conj (q ^ (k : ℕ)) from rfl, mul_comm]; exact azimuth_conj_mul N k
    simp [hz]
  · have hpow (i : ℕ) : (q ^ i) ^ (N + 1) = 1 := by
      rw [pow_right_comm, (azimuth_primitive N).pow_eq_one, one_pow]
    have hzpow : z ^ (N + 1) = 1 := by
      rw [show z = _ from rfl, mul_pow, ← map_pow, hpow, hpow, map_one, mul_one]
    have hz : z ≠ 1 := by
      intro hz
      apply hkl
      apply Fin.ext
      apply (azimuth_primitive N).pow_inj k.isLt l.isLt
      calc
        q ^ (k : ℕ) = z * q ^ (l : ℕ) := by
          change q ^ (k : ℕ) = (q ^ (k : ℕ) * conj (q ^ (l : ℕ))) * q ^ (l : ℕ)
          rw [mul_assoc, azimuth_conj_mul, mul_one]
        _ = q ^ (l : ℕ) := by rw [hz, one_mul]
    rw [ite_eq_right hkl, Fin.sum_univ_eq_sum_range]
    have hgeom := geom_sum_mul z (N + 1)
    rw [hzpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz)

/-- The rank-one projector of the symmetric product state. -/
def projector {D : Type*} (v : D → ℂ) : Matrix D D ℂ := vecMulVec v (star v)

/-- Averaging the equidistant azimuths removes every off-diagonal entry
and leaves the polar population on the diagonal as in Eqs. (11)–(12). -/
theorem azimuth_projector_sum (N : ℕ) (θ : ℝ) (k l : Fin (N + 1)) :
    ∑ s : Fin (N + 1), projector (symmetricKet N (guess N θ s)) k l =
      if k = l then ((N + 1 : ℕ) : ℂ) * Complex.normSq (polarAmplitude N θ k) else 0 := by
  calc
    _ = (polarAmplitude N θ k * conj (polarAmplitude N θ l)) *
        ∑ s : Fin (N + 1), (azimuthRoot N ^ (k : ℕ) * conj (azimuthRoot N ^ (l : ℕ))) ^ (s : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [projector, Matrix.vecMulVec_apply, Pi.star_apply, symmetric_guess]
      change (polarAmplitude N θ k * (azimuthRoot N ^ (k : ℕ)) ^ (s : ℕ)) *
        conj (polarAmplitude N θ l * (azimuthRoot N ^ (l : ℕ)) ^ (s : ℕ)) = _
      rw [map_mul, map_pow, mul_pow]
      ring
    _ = _ := by
      rw [azimuth_sum]
      split_ifs with h
      · subst l
        rw [Complex.mul_conj, mul_comm]
      · rw [mul_zero]

/-- The weight equation (12) for the selected polar angles. -/
def PolarComplete {R : Type*} [Fintype R] (N : ℕ) (θ w : R → ℝ) : Prop :=
  ∀ k : Fin (N + 1), ∑ r, w r * Complex.normSq (polarAmplitude N (θ r) k) = 1

/-- The finite measurement effect for the chosen polar and azimuth indices. -/
noncomputable def effect {R : Type*} (N : ℕ) (θ w : R → ℝ) (r : R) (s : Fin (N + 1)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ((w r / (N + 1 : ℕ) : ℝ) : ℂ) • projector (symmetricKet N (guess N (θ r) s))

/-- Nonnegative polar weights make every finite angular effect positive. -/
theorem angular_effect_positive {R : Type*} (N : ℕ) (θ w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (r : R) (s : Fin (N + 1)) : (effect N θ w r s).PosSemidef := by
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul
    (Complex.zero_le_real.mpr (div_nonneg (hw r) (by positivity)))

/-- If the polar weights satisfy (12), the off-diagonal cancellation
gives the actual identity resolution (11) of the finite POVM. -/
theorem angular_effect_complete {R : Type*} [Fintype R] (N : ℕ) (θ w : R → ℝ)
    (hp : PolarComplete N θ w) : (∑ r, ∑ s, effect N θ w r s) = 1 := by
  ext k l
  simp only [Matrix.sum_apply, effect, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    azimuth_projector_sum]
  by_cases h : k = l
  · subst l
    have hN : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hcast := congrArg Complex.ofReal (hp k)
    push_cast at hcast
    simpa [hN, ← mul_assoc, div_mul_cancel₀] using hcast
  · simp [h]

/-- The diagonal populations of the polar ket sum to one. -/
theorem polar_population_sum (N : ℕ) (θ : ℝ) :
    ∑ k, Complex.normSq (polarAmplitude N θ k) = 1 := by
  have hn := symmetric_overlap N (guess N θ 0) (guess N θ 0)
  rw [guess_normalized, one_pow] at hn
  have hket : symmetricKet N (guess N θ 0) = polarAmplitude N θ := by
    funext k
    rw [symmetric_guess, Fin.val_zero, pow_zero, mul_one]
  rw [hket] at hn
  have h := congrArg Complex.re hn
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  change Complex.normSq (polarAmplitude N θ k) = (conj (polarAmplitude N θ k) * polarAmplitude N θ k).re
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- The polar populations are the binomial masses of the symmetric product ket. -/
theorem polar_population_formula (N : ℕ) (θ : ℝ) (k : Fin (N + 1)) :
    Complex.normSq (polarAmplitude N θ k) = (N.choose k : ℝ) *
      (Real.cos (θ / 2) ^ 2) ^ (N - k) * (Real.sin (θ / 2) ^ 2) ^ (k : ℕ) := by
  rw [polarAmplitude, Complex.normSq_ofReal, ← pow_two, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    pow_right_comm _ (N - k) 2, pow_right_comm _ (k : ℕ) 2]

/-- Every polar solution of (12) has total weight N+1. -/
theorem angular_weight_sum {R : Type*} [Fintype R] (N : ℕ) (θ w : R → ℝ)
    (hp : PolarComplete N θ w) : ∑ r, w r = (N + 1 : ℕ) := by
  calc
    _ = ∑ r, ∑ k, w r * Complex.normSq (polarAmplitude N (θ r) k) := by
      simp only [← Finset.mul_sum, polar_population_sum, mul_one]
    _ = ∑ _ : Fin (N + 1), (1 : ℝ) := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => hp k
    _ = _ := by simp

/-- The source's equidistant polar grid for two copies. -/
noncomputable def twoAngles : Fin 3 → ℝ := ![0, Real.pi / 2, Real.pi]

/-- Solving the three polar equations for two copies gives these weights. -/
noncomputable def twoWeights : Fin 3 → ℝ := ![1 / 2, 2, 1 / 2]

/-- The actual N = 2 angular grid has a nonnegative polar solution of (12). -/
theorem two_polar_complete : PolarComplete 2 twoAngles twoWeights ∧ ∀ r, 0 ≤ twoWeights r := by
  constructor
  · intro k
    have hhalf : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hquarter : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
    fin_cases k <;>
      norm_num [polar_population_formula, twoAngles, twoWeights, Fin.sum_univ_three,
        hquarter, Real.cos_pi_div_four, Real.sin_pi_div_four, hhalf]
  · intro r
    fin_cases r <;> norm_num [twoWeights]

end QatlibQuantumMeasurement.Papers.DerkaFinite97
