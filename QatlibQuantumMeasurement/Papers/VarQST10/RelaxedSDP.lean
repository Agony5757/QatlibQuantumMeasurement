module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.VarQST10

open Matrix
open scoped ComplexOrder ComplexConjugate

variable {n m k : ℕ}

/-- The real trace pairing used for effects on a finite matrix state. -/
def effectValue (P ρ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (ρ * P).trace.re

/-- For Hermitian states and effects, the real expectation is the actual
complex matrix trace pairing, viewed as a real number. -/
theorem trace_real {P ρ : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.IsHermitian) (hρ : ρ.IsHermitian) :
    ((effectValue P ρ : ℝ) : ℂ) = (ρ * P).trace := by
  have hConj : conj (ρ * P).trace = (ρ * P).trace := by
    change star (ρ * P).trace = (ρ * P).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.eq, hρ.eq,
      Matrix.trace_mul_comm P ρ]
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.mp hConj
  simp [effectValue, hx]

private theorem effect_mix (P ρ σ : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) :
    effectValue P (a • ρ + b • σ) = a * effectValue P ρ + b * effectValue P σ := by
  simp [effectValue, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re]

/-- The cost Hamiltonian in Eq. (8) is the sum of the unmeasured projectors. -/
def costHamiltonian (Q : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ j, Q j

/-- Eq. (9) expresses the cost as the sum of the unmeasured matrix
expectations. -/
theorem cost_eq_sum (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    effectValue (costHamiltonian Q) ρ = ∑ j, effectValue (Q j) ρ := by
  simp [effectValue, costHamiltonian, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- The state, nonnegative slack, and multiplicative data bands of Eq. (16).
The slack variables are free above their lower bound of zero. -/
def SDPFeasible (P : Fin m → Matrix (Fin n) (Fin n) ℂ) (p : Fin m → ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (Δ : Fin m → ℝ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ i,
    0 ≤ Δ i ∧ (1 - Δ i) * p i ≤ effectValue (P i) ρ ∧
      effectValue (P i) ρ ≤ (1 + Δ i) * p i

/-- The relaxed objective in Eq. (16) adds the measured slacks to the
unmeasured cost in Eq. (9). -/
def sdpObjective (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (x : Matrix (Fin n) (Fin n) ℂ × (Fin m → ℝ)) : ℝ :=
  effectValue (costHamiltonian Q) x.1 + ∑ i, x.2 i

/-- The objective of Eq. (16) is linear in the state and the measured slacks. -/
theorem objective_mix (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (x y : Matrix (Fin n) (Fin n) ℂ × (Fin m → ℝ)) (a b : ℝ) :
    sdpObjective Q (a • x + b • y) =
      a * sdpObjective Q x + b * sdpObjective Q y := by
  change effectValue (costHamiltonian Q) (a • x.1 + b • y.1) +
    (∑ i : Fin m, (a * x.2 i + b * y.2 i)) = _
  rw [effect_mix, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold sdpObjective
  ring

/-- Eq. (16) has a convex feasible set in the joint state and slack variables. -/
theorem feasible_convex (P : Fin m → Matrix (Fin n) (Fin n) ℂ) (p : Fin m → ℝ) :
    Convex ℝ {x : Matrix (Fin n) (Fin n) ℂ × (Fin m → ℝ) |
      SDPFeasible P p x.1 x.2} := by
  intro x hx y hy a b ha hb hab
  change SDPFeasible P p x.1 x.2 at hx
  change SDPFeasible P p y.1 y.2 at hy
  change SDPFeasible P p (a • x.1 + b • y.1) (a • x.2 + b • y.2)
  rcases hx with ⟨hxPSD, hxtr, hxfit⟩
  rcases hy with ⟨hyPSD, hytr, hyfit⟩
  refine ⟨(hxPSD.smul ha).add (hyPSD.smul hb), ?_, ?_⟩
  · simp only [Matrix.trace_add, Matrix.trace_smul, hxtr, hytr, Complex.real_smul, mul_one]
    exact_mod_cast hab
  · intro i
    rcases hxfit i with ⟨hxa, hxlo, hxhi⟩
    rcases hyfit i with ⟨hya, hylo, hyhi⟩
    change 0 ≤ a * x.2 i + b * y.2 i ∧
      (1 - (a * x.2 i + b * y.2 i)) * p i ≤ effectValue (P i) (a • x.1 + b • y.1) ∧
        effectValue (P i) (a • x.1 + b • y.1) ≤ (1 + (a * x.2 i + b * y.2 i)) * p i
    refine ⟨add_nonneg (mul_nonneg ha hxa) (mul_nonneg hb hya), ?_, ?_⟩
    · rw [effect_mix]
      calc
        (1 - (a * x.2 i + b * y.2 i)) * p i =
            a * ((1 - x.2 i) * p i) + b * ((1 - y.2 i) * p i) := by
          linear_combination -(p i) * hab
        _ ≤ a * effectValue (P i) x.1 + b * effectValue (P i) y.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hxlo ha) (mul_le_mul_of_nonneg_left hylo hb)
    · rw [effect_mix]
      calc
        a * effectValue (P i) x.1 + b * effectValue (P i) y.1 ≤
            a * ((1 + x.2 i) * p i) + b * ((1 + y.2 i) * p i) :=
          add_le_add (mul_le_mul_of_nonneg_left hxhi ha) (mul_le_mul_of_nonneg_left hyhi hb)
        _ = (1 + (a * x.2 i + b * y.2 i)) * p i := by
          linear_combination (p i) * hab

/-- The maximally mixed matrix used as a witness for the relaxed constraints. -/
noncomputable def mixedState (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (n : ℝ)) • 1

/-- The relative slack that fits a given expectation to positive data. -/
noncomputable def fitSlack (x p : ℝ) : ℝ :=
  |x - p| / p

/-- In positive finite dimension and for strictly positive measured
probabilities, the maximally mixed matrix and its relative slacks satisfy
every constraint of Eq. (16). -/
theorem mixed_feasible (hn : 0 < n)
    (P : Fin m → Matrix (Fin n) (Fin n) ℂ) (p : Fin m → ℝ) (hp : ∀ i, 0 < p i) :
    SDPFeasible P p (mixedState n) (fun i => fitSlack (effectValue (P i) (mixedState n)) (p i)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨Matrix.PosSemidef.one.smul (div_nonneg zero_le_one hnr.le), ?_, ?_⟩
  · rw [mixedState, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, div_mul_cancel₀ _ hnc]
  · intro i
    let x := effectValue (P i) (mixedState n)
    have hSlack : fitSlack x (p i) * p i = |x - p i| := div_mul_cancel₀ _ (hp i).ne'
    have hlo := neg_abs_le (x - p i)
    have hhi := le_abs_self (x - p i)
    refine ⟨div_nonneg (abs_nonneg _) (hp i).le, ?_, ?_⟩
    · change (1 - fitSlack x (p i)) * p i ≤ x
      rw [sub_mul, one_mul, hSlack]
      linarith
    · change x ≤ (1 + fitSlack x (p i)) * p i
      rw [add_mul, one_mul, hSlack]
      linarith

end QatlibQuantumMeasurement.Papers.VarQST10
