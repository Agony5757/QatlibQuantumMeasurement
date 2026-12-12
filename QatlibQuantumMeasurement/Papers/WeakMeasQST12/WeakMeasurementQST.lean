module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# State tomography via weak measurements

Algebraic core of Shengjun Wu, *State tomography via weak measurements*,
arXiv:1212.3655v1.

The file records three layers of the argument of the paper:

* the read-out identities (20) and (21), which identify the real and imaginary
  parts of a weak value with the average position and momentum shifts of the
  pointer;
* the linear reconstruction of pure-state coefficients (2)-(8) and of
  density-matrix elements (11)-(12) from tables of weak values;
* error-propagation bounds controlling how read-out errors reach the
  reconstructed state.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.WeakMeasQST12

/-! ## Pointer shifts of a weak measurement -/

/-- The average pointer-position shift (20), `δq = g Re W`. -/
public def pointerPositionShift (g : ℝ) (W : ℂ) : ℝ := g * W.re

/-- The average pointer-momentum shift (21), `δp = 2 g (Δp)^2 Im W`. -/
public def pointerMomentumShift (g dp : ℝ) (W : ℂ) : ℝ := 2 * g * dp ^ 2 * W.im

/-- Equation (20): the average pointer-position shift is `g` times the real part of the weak
value. -/
public theorem pointerPositionShift_eq (g : ℝ) (W : ℂ) :
    pointerPositionShift g W = g * W.re := rfl

/-- Equation (21): the average pointer-momentum shift is `2 g (Δp)^2` times the imaginary part
of the weak value. -/
public theorem pointerMomentumShift_eq (g dp : ℝ) (W : ℂ) :
    pointerMomentumShift g dp W = 2 * g * dp ^ 2 * W.im := rfl

/-- Equation (20) solved for the weak value: a nonvanishing interaction strength recovers `Re W`
from the measured pointer-position shift. -/
public theorem re_of_pointerPositionShift (g : ℝ) (W : ℂ) (hg : g ≠ 0) :
    pointerPositionShift g W / g = W.re := by
  unfold pointerPositionShift
  rw [mul_comm g W.re, mul_div_assoc, div_self hg, mul_one]

/-- Equation (21) solved for the weak value: a nonvanishing coefficient recovers `Im W` from the
measured pointer-momentum shift. -/
public theorem im_of_pointerMomentumShift (g dp : ℝ) (W : ℂ) (h : 2 * g * dp ^ 2 ≠ 0) :
    pointerMomentumShift g dp W / (2 * g * dp ^ 2) = W.im := by
  unfold pointerMomentumShift
  rw [mul_comm (2 * g * dp ^ 2) W.im, mul_div_assoc, div_self h, mul_one]

/-- Equations (20)-(21): equal pointer shifts for two weak values force the weak values to
coincide, so the real and imaginary parts are exactly the data read out. -/
public theorem weakValue_determined_by_shifts (g dp : ℝ) (W W' : ℂ) (hg : g ≠ 0)
    (hdp : 2 * g * dp ^ 2 ≠ 0)
    (hq : pointerPositionShift g W = pointerPositionShift g W')
    (hp : pointerMomentumShift g dp W = pointerMomentumShift g dp W') : W = W' := by
  have hre : W.re = W'.re := by
    have h1 : g * W.re = g * W'.re := by
      simpa [pointerPositionShift] using hq
    exact mul_left_cancel₀ hg h1
  have him : W.im = W'.im := by
    have h1 : 2 * g * dp ^ 2 * W.im = 2 * g * dp ^ 2 * W'.im := by
      simpa [pointerMomentumShift] using hp
    exact mul_left_cancel₀ hdp h1
  exact Complex.ext hre him

/-! ## The weak value as a trace ratio -/

/-- Equation (22): the weak value of `A` for the initial state `rho` and the postselection
`post`, as the ratio of the two traces. -/
public noncomputable def weakValue {d : ℕ} (post A rho : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  (post * A * rho).trace / (post * rho).trace

/-- Equations (10) and (22): the weak value times the postselection probability equals the joint
trace, `W Tr(Π ρ) = Tr(Π A ρ)`. -/
public theorem weakValue_mul_probability {d : ℕ} (post A rho : Matrix (Fin d) (Fin d) ℂ)
    (h : (post * rho).trace ≠ 0) :
    weakValue post A rho * (post * rho).trace = (post * A * rho).trace := by
  unfold weakValue
  field_simp [h]

/-! ## Linear reconstruction of a pure state -/

/-- The coefficient (4) read out from the `j`-th data subset, `ψ_i = W_ji ⟨b_j|ψ⟩ / β_ji`. -/
public noncomputable def pureCoeff (W c beta : ℂ) : ℂ := W * c / beta

/-- Equations (3)-(4): the reconstructed coefficient reproduces the read-out relation
`ψ_i β_ji = W_ji ⟨b_j|ψ⟩`. -/
public theorem pureCoeff_mul_beta (W c beta : ℂ) (hbeta : beta ≠ 0) :
    pureCoeff W c beta * beta = W * c := by
  unfold pureCoeff
  field_simp [hbeta]

/-- Equation (4): whenever `W_ji ⟨b_j|ψ⟩ = β_ji ψ_i`, the coefficient is read out as
`ψ_i = W_ji ⟨b_j|ψ⟩ / β_ji`. -/
public theorem pureState_coeff_eq (W c beta psi : ℂ) (hbeta : beta ≠ 0)
    (h : W * c = beta * psi) : psi = pureCoeff W c beta := by
  unfold pureCoeff
  rw [eq_div_iff hbeta, mul_comm psi beta]
  exact h.symm

/-- Equation (8): the read-out coefficient `η_j = ⟨b_j|φ⟩ / W_j`. -/
public noncomputable def etaCoeff (phiC W : ℂ) : ℂ := phiC / W

/-- Equations (7)-(8): from `W_j ⟨b_j|ψ⟩ = ⟨b_j|φ⟩ ⟨φ|ψ⟩` the overlap of the unknown state
with the postselected state is `⟨b_j|ψ⟩ = η_j ⟨φ|ψ⟩`. -/
public theorem pureState_overlap_eq (phiC W psi c : ℂ) (hW : W ≠ 0)
    (h : W * psi = phiC * c) : psi = etaCoeff phiC W * c := by
  unfold etaCoeff
  rw [div_mul_eq_mul_div, ← h]
  rw [mul_comm W psi, mul_div_assoc, div_self hW, mul_one]

/-! ## Linear reconstruction from a weak-value table -/

/-- The linear reconstruction (11) of the matrix element `⟨a_i|ρ|a_j⟩` from the table `W` of
weak values, weighted by the postselection probabilities `P` and the overlaps `beta`. -/
public noncomputable def tableReconstruct {κ ι : Type*} [Fintype κ]
    (P : κ → ℂ) (beta : κ → ι → ℂ) (W : κ → ι → ℂ) (i j : ι) : ℂ :=
  ∑ k, P k * (beta k j / beta k i) * W k i

/-- Equation (11): the reconstructed matrix element is additive in the weak-value table, so the
density matrix is a linear functional of the directly accessible weak values. -/
public theorem tableReconstruct_add {κ ι : Type*} [Fintype κ]
    (P : κ → ℂ) (beta : κ → ι → ℂ) (W W' : κ → ι → ℂ) (i j : ι) :
    tableReconstruct P beta (W + W') i j
      = tableReconstruct P beta W i j + tableReconstruct P beta W' i j := by
  simp [tableReconstruct, mul_add, Finset.sum_add_distrib]

/-- Equation (11): rescaling the weak-value table rescales the reconstructed matrix element. -/
public theorem tableReconstruct_smul {κ ι : Type*} [Fintype κ]
    (P : κ → ℂ) (beta : κ → ι → ℂ) (W : κ → ι → ℂ) (c : ℂ) (i j : ι) :
    tableReconstruct P beta (fun k i' => c * W k i') i j
      = c * tableReconstruct P beta W i j := by
  unfold tableReconstruct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- Equations (11)-(12): if the read-out matrix `A` of the weak-value table admits a left
inverse `K`, the reconstruction recovers every component of the state exactly. -/
public theorem weakValueTable_reconstruct_exact {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (A : ι → κ → ℂ) (K : κ → ι → ℂ)
    (hInv : ∀ m m', (∑ i, K m i * A i m') = if m = m' then 1 else 0)
    (x : κ → ℂ) (m : κ) :
    (∑ i, K m i * (∑ m', A i m' * x m')) = x m := by
  have hdelta : (∑ m', (if m = m' then 1 else 0) * x m') = x m := by
    refine (Finset.sum_eq_single (s := Finset.univ) m ?_ ?_).trans ?_
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hmem
      exact absurd (Finset.mem_univ m) hmem
    · simp
  calc
    (∑ i, K m i * (∑ m', A i m' * x m')) = ∑ i, ∑ m', (K m i * A i m') * x m' := by
      simp only [Finset.mul_sum, ← mul_assoc]
    _ = ∑ m', ∑ i, (K m i * A i m') * x m' := by
      rw [Finset.sum_comm]
    _ = ∑ m', (∑ i, K m i * A i m') * x m' := by
      simp only [Finset.sum_mul]
    _ = ∑ m', (if m = m' then 1 else 0) * x m' := by
      exact Finset.sum_congr rfl (fun m' _ => by rw [hInv m m'])
    _ = x m := hdelta

/-! ## Error propagation -/

/-- Error propagation for the linear reconstruction (11)-(12): if every table entry carries an
error of at most `eps`, the reconstructed real matrix element deviates by at most the weighted
sum of the errors. -/
public theorem linear_readout_error_bound {ι : Type*} [Fintype ι]
    (c x y eps : ι → ℝ) (h : ∀ i, |x i - y i| ≤ eps i) :
    |(∑ i, c i * x i) - ∑ i, c i * y i| ≤ ∑ i, |c i| * eps i := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs (s := Finset.univ)
    (f := fun i => c i * x i - c i * y i)).trans ?_
  refine Finset.sum_le_sum ?_
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg (c i))

/-- Error propagation (5): the coefficient read out from a weak value inherits the weak-value
error scaled by the fixed overlap factor. -/
public theorem coefficient_error_bound (c w w' : ℂ) (eps : ℝ) (h : ‖w - w'‖ ≤ eps) :
    ‖c * w - c * w'‖ ≤ ‖c‖ * eps := by
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg c)

/-- Error propagation for (20): an error of the pointer position shift passes to `Re W` divided
by `|g|`. -/
public theorem positionShift_error (x y g : ℝ) :
    |x / g - y / g| = |x - y| / |g| := by
  rw [← sub_div, abs_div]

/-! ## The orthogonal case of partial state tomography -/

/-- Equations (15)-(18): for orthogonal `|a⟩`, `|b⟩` the weak value of
`C = |c⟩⟨c|` with `|c⟩ = (|a⟩ + |b⟩)/√2` reconstructs the matrix element through
`⟨b|ρ|a⟩ = ⟨a|ρ|a⟩ (2W - 1)`. -/
public theorem orthogonal_readout (rhoA rhoBA W : ℂ) (hA : rhoA ≠ 0)
    (hW : W = (1 + rhoBA / rhoA) / 2) : rhoBA = rhoA * (2 * W - 1) := by
  have h2 : 2 * W - 1 = rhoBA / rhoA := by
    rw [hW]
    ring
  rw [h2, ← mul_div_assoc, mul_comm rhoA rhoBA, mul_div_assoc, div_self hA, mul_one]

/-! ## Normalization and global phase -/

/-- Equation (5): the normalized weights `‖v_i‖^2 / ∑_i ‖v_i‖^2` add up to one, so normalization
removes the unknown overlap factor. -/
public theorem normalization_weights_sum_one {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (hS : (∑ i, ‖v i‖ ^ 2) ≠ 0) :
    (∑ i, ‖v i‖ ^ 2 / (∑ i, ‖v i‖ ^ 2)) = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ hS]

/-- Equation (5), global phase: the overall phase of the state is unphysical, so a unit-modulus
factor does not change the read-out magnitude. -/
public theorem phase_invariance (c z : ℂ) (hc : ‖c‖ = 1) : ‖c * z‖ = ‖z‖ := by
  rw [norm_mul, hc, one_mul]

/-- Equation (4): the magnitude of the read-out coefficient is the ratio of the magnitudes of
the weak value and of the fixed overlap. -/
public theorem pureCoeff_norm (W c beta : ℂ) :
    ‖pureCoeff W c beta‖ = ‖W * c‖ / ‖beta‖ := by
  unfold pureCoeff
  rw [norm_div]

end QatlibQuantumMeasurement.Papers.WeakMeasQST12
