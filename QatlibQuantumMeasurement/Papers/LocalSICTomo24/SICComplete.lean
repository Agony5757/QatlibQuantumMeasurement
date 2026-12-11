module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SICFactor
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open scoped ComplexConjugate

private theorem sic_phase_sum :
    let ω := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
    1 + ω + conj ω = 0 := by
  let x : ℂ := 2 * (Real.pi : ℂ) * Complex.I / 3
  let ω : ℂ := Complex.exp x
  change 1 + ω + conj ω = 0
  have hx : x = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    dsimp [x]
    push_cast
    ring
  have hxconj : conj x = -x := by
    rw [hx, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hcube : ω ^ 3 = 1 := by
    rw [show ω ^ 3 = Complex.exp ((3 : ℕ) * x) from (Complex.exp_nat_mul x 3).symm]
    rw [show ((3 : ℕ) : ℂ) * x = 2 * (Real.pi : ℂ) * Complex.I by dsimp [x]; ring]
    exact Complex.exp_two_pi_mul_I
  have hne : ω ≠ 1 := by
    intro h
    have hh : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) / (3 : ℕ)) = 1 := by
      simpa [ω, x] using h
    have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 3) (by decide)).mp hh
    omega
  have hsq : conj ω = ω ^ 2 := by
    change conj (Complex.exp x) = ω ^ 2
    rw [← Complex.exp_conj, hxconj]
    have hmul : Complex.exp (-x) * ω = 1 := by
      change Complex.exp (-x) * Complex.exp x = 1
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    apply (mul_right_inj' (Complex.exp_ne_zero x : ω ≠ 0)).mp
    change ω * Complex.exp (-x) = ω * ω ^ 2
    rw [mul_comm ω (Complex.exp (-x)), hmul, ← pow_succ', hcube]
  rw [hsq]
  have hzero : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    calc
      _ = ω ^ 3 - 1 := by ring
      _ = 0 := by rw [hcube, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- The four fixed local SIC coefficient matrices in Eqs. (3) and (7)
sum to the identity, including cancellation of the opposite phases. -/
theorem sum_sicWeight (s t : Bool) :
    (∑ m : Fin 4, sicWeight m s t) = if s = t then 1 else 0 := by
  have hphase := sic_phase_sum
  dsimp at hphase
  have hc := congrArg (starRingEnd ℂ) hphase
  simp only [map_add, map_one, map_zero, starRingEnd_self_apply] at hc
  cases s <;> cases t <;> norm_num [Fin.sum_univ_succ, sicWeight]
  · linear_combination (Real.sqrt 2 : ℂ) / 6 * hphase
  · linear_combination (Real.sqrt 2 : ℂ) / 6 * hc

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
