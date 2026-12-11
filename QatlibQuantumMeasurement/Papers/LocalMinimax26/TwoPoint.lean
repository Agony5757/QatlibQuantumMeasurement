module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalMinimax26

variable {X : Type*} [PseudoMetricSpace X]

/-- Two-alternative nearest-neighbour decoder.  The point `x` is assigned to
`a` when it is at least as close to `a` as to `b`, and to `b` otherwise.  Thus
the tie rule is explicitly "choose `a`". -/
noncomputable def nearestAlternative (a b x : X) : X :=
  if dist x a ≤ dist x b then a else b

/-- If `a` and `b` are separated by more than `2 * δ`, then every point within
`δ` of `a` is strictly closer to `a` than to `b`. -/
theorem dist_lt_dist_of_close_left
    {a b x : X} {δ : ℝ} (hsep : 2 * δ < dist a b) (hx : dist x a ≤ δ) :
    dist x a < dist x b := by
  have htri : dist a b ≤ dist x a + dist x b := by
    calc
      dist a b ≤ dist a x + dist x b := dist_triangle a x b
      _ = dist x a + dist x b := by rw [dist_comm a x]
  linarith

/-- If `a` and `b` are separated by more than `2 * δ`, then every point within
`δ` of `b` is strictly closer to `b` than to `a`. -/
theorem dist_lt_dist_of_close_right
    {a b x : X} {δ : ℝ} (hsep : 2 * δ < dist a b) (hx : dist x b ≤ δ) :
    dist x b < dist x a := by
  have htri : dist a b ≤ dist x b + dist x a := by
    calc
      dist a b ≤ dist a x + dist x b := dist_triangle a x b
      _ = dist x a + dist x b := by rw [dist_comm a x]
      _ = dist x b + dist x a := by
        rw [add_comm (dist x a) (dist x b)]
  linarith

/-- Under the same separation, the nearest-alternative decoder assigns every
point in the `δ`-ball around `a` to `a`.  The tie rule is not needed in this
case, because the point is strictly closer to `a`. -/
theorem nearestAlternative_eq_left
    {a b x : X} {δ : ℝ} (hsep : 2 * δ < dist a b) (hx : dist x a ≤ δ) :
    nearestAlternative a b x = a := by
  have hlt : dist x a < dist x b := dist_lt_dist_of_close_left hsep hx
  unfold nearestAlternative
  exact ite_eq_left (le_of_lt hlt)

/-- Under the same separation, the nearest-alternative decoder assigns every
point in the `δ`-ball around `b` to `b`. -/
theorem nearestAlternative_eq_right
    {a b x : X} {δ : ℝ} (hsep : 2 * δ < dist a b) (hx : dist x b ≤ δ) :
    nearestAlternative a b x = b := by
  have hlt : dist x b < dist x a := dist_lt_dist_of_close_right hsep hx
  unfold nearestAlternative
  exact ite_eq_right (not_le.mpr hlt)

/-- A separated pair has distinct endpoints when `δ` is nonnegative.  This is
the only place where the sign of `δ` is used. -/
private theorem ne_of_two_mul_lt_dist
    {a b : X} {δ : ℝ} (hδ : 0 ≤ δ) (hsep : 2 * δ < dist a b) : a ≠ b := by
  intro hab
  rw [hab, dist_self] at hsep
  linarith

/-- Wrong-side error: if the decoder chooses `b` while `a` is the left
alternative, then the estimate is farther than `δ` from `a`.  Equivalently, a
wrong nearest-alternative decision forces distance error greater than `δ`. -/
theorem wrong_side_left_implies_dist_gt
    {a b x : X} {δ : ℝ} (hδ : 0 ≤ δ) (hsep : 2 * δ < dist a b)
    (hdec : nearestAlternative a b x = b) : δ < dist x a := by
  by_contra h
  have hx : dist x a ≤ δ := le_of_not_gt h
  have hclass : nearestAlternative a b x = a :=
    nearestAlternative_eq_left hsep hx
  rw [hclass] at hdec
  exact (ne_of_two_mul_lt_dist hδ hsep) hdec

/-- Symmetric wrong-side error: if the decoder chooses `a` while `b` is the
right alternative, then the estimate is farther than `δ` from `b`. -/
theorem wrong_side_right_implies_dist_gt
    {a b x : X} {δ : ℝ} (hδ : 0 ≤ δ) (hsep : 2 * δ < dist a b)
    (hdec : nearestAlternative a b x = a) : δ < dist x b := by
  by_contra h
  have hx : dist x b ≤ δ := le_of_not_gt h
  have hclass : nearestAlternative a b x = b :=
    nearestAlternative_eq_right hsep hx
  rw [hclass] at hdec
  exact (ne_of_two_mul_lt_dist hδ hsep) hdec.symm

end QatlibQuantumMeasurement.Papers.LocalMinimax26
