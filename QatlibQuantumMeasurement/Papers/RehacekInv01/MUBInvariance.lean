module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Invariant information and quantum state estimation

Formalization of the algebraic content of Eqs. (1)–(10) of
J. Řeháček and Z. Hradil, *Invariant information and quantum state estimation*,
fixed edition arXiv:quant-ph/0111115v1.
-/

namespace QatlibQuantumMeasurement.Papers.RehacekInv01

open Finset

@[expose] public section

/-- Auxiliary expansion behind Eq. (10) and the Brukner–Zeilinger identity. -/
public theorem sum_sq_sub_const {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ → ℝ) (c : ℝ) :
    (∑ a, ∑ b, (p a b - c) ^ 2) =
      (∑ a, ∑ b, (p a b) ^ 2) - 2 * c * (∑ a, ∑ b, p a b) +
        ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * c ^ 2 := by
  have hpt : ∀ a b, (p a b - c) ^ 2 = (p a b) ^ 2 - 2 * c * p a b + c ^ 2 := by
    intro a b
    ring
  have hinner : ∀ a, (∑ b, (p a b - c) ^ 2) =
      (∑ b, (p a b) ^ 2) - 2 * c * (∑ b, p a b) + (Fintype.card κ : ℝ) * c ^ 2 := by
    intro a
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    (∑ a, ∑ b, (p a b - c) ^ 2)
        = ∑ a, ((∑ b, (p a b) ^ 2) - 2 * c * (∑ b, p a b) +
            (Fintype.card κ : ℝ) * c ^ 2) :=
          Finset.sum_congr rfl fun a _ => hinner a
    _ = (∑ a, ∑ b, (p a b) ^ 2) - 2 * c * (∑ a, ∑ b, p a b) +
          ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * c ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Operator-space data of a quorum of `d + 1` bases of size `d` equipped with a
bilinear Hilbert–Schmidt form, an identity operator `one`, a state `rho`, and
projectors `proj a j`. -/
public structure MUBData (V : Type*) [AddCommGroup V] [Module ℝ V] where
  d : ℕ
  hs : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  one : V
  rho : V
  proj : Fin (d + 1) → Fin d → V

/-- Axioms of a complete quorum of `d + 1` mutually unbiased bases in
quant-ph/0111115v1, Eqs. (2), (4)–(5): positive dimension, symmetric
Hilbert–Schmidt form, unit-trace state and projectors, complementarity,
resolution of the identity, and state expansion in the quorum. -/
public def MUBData.IsValid (s : MUBData V) : Prop :=
  0 < s.d ∧
  (∀ x y : V, s.hs x y = s.hs y x) ∧
  s.hs s.rho s.one = 1 ∧
  (∀ (a : Fin (s.d + 1)) (j : Fin s.d), s.hs (s.proj a j) s.one = 1) ∧
  (∀ (a b : Fin (s.d + 1)) (j k : Fin s.d),
    s.hs (s.proj a j) (s.proj b k) =
      if a = b then (if j = k then (1 : ℝ) else 0) else (s.d : ℝ)⁻¹) ∧
  (∑ a : Fin (s.d + 1), ∑ j : Fin s.d, s.proj a j) = ((s.d : ℝ) + 1) • s.one ∧
  s.rho = ∑ a : Fin (s.d + 1), ∑ j : Fin s.d,
    (s.hs s.rho (s.proj a j) - ((s.d : ℝ) + 1)⁻¹) • s.proj a j

/-- Born probability `p_{a,j} = Tr(ρ̄ P_{a,j})` of the outcome `(a,j)`. -/
public def MUBData.prob (s : MUBData V) (a : Fin (s.d + 1)) (j : Fin s.d) : ℝ :=
  s.hs s.rho (s.proj a j)

/-- Additivity of the Hilbert–Schmidt form in its second argument. -/
public theorem hs_sum_right (s : MUBData V) (x : V) {ι : Type*} [Fintype ι]
    (f : ι → V) : s.hs x (∑ i, f i) = ∑ i, s.hs x (f i) := by
  rw [map_sum]

/-- Bilinearity of the Hilbert–Schmidt form with respect to a finite linear
combination. -/
public theorem hs_sum_smul (s : MUBData V) (x : V) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (f : ι → V) : s.hs x (∑ i, c i • f i) = ∑ i, c i * s.hs x (f i) := by
  rw [hs_sum_right]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

/-- Bilinearity of the Hilbert–Schmidt form with respect to a doubly indexed finite
linear combination. -/
public theorem hs_sum_smul₂ (s : MUBData V) (x : V)
    (c : Fin (s.d + 1) → Fin s.d → ℝ) (f : Fin (s.d + 1) → Fin s.d → V) :
    s.hs x (∑ a, ∑ j, c a j • f a j) = ∑ a, ∑ j, c a j * s.hs x (f a j) := by
  rw [hs_sum_right]
  exact Finset.sum_congr rfl fun a _ => hs_sum_smul s x (c a) (f a)

/-- Normalization of the Born probabilities: `∑_{a,j} p_{a,j} = d + 1`. -/
public theorem sum_prob (s : MUBData V) (hv : s.IsValid) :
    (∑ a, ∑ j, s.prob a j) = (s.d : ℝ) + 1 := by
  rcases hv with ⟨_, _, htr, _, _, hcomp, _⟩
  have h : s.hs s.rho (∑ a : Fin (s.d + 1), ∑ j : Fin s.d, s.proj a j) =
      ∑ a : Fin (s.d + 1), ∑ j : Fin s.d, s.prob a j := by
    rw [hs_sum_right]
    exact Finset.sum_congr rfl fun a _ => hs_sum_right s s.rho (fun j => s.proj a j)
  rw [← h, hcomp, map_smul, htr]
  simp [smul_eq_mul]

/-- Eqs. (4)–(7): the state reconstructed from the measured probabilities is
`ρ = ∑_{a,j} p_{a,j} P_{a,j} - 1`. -/
public theorem reconstruction (s : MUBData V) (hv : s.IsValid) :
    s.rho = (∑ a, ∑ j, s.prob a j • s.proj a j) - s.one := by
  rcases hv with ⟨_, _, _, _, _, hcomp, hdecomp⟩
  simp only [MUBData.prob]
  have hc : ((s.d : ℝ) + 1) ≠ 0 := by positivity
  have hsplit : (∑ a : Fin (s.d + 1), ∑ j : Fin s.d,
        (s.hs s.rho (s.proj a j) - ((s.d : ℝ) + 1)⁻¹) • s.proj a j) =
      (∑ a : Fin (s.d + 1), ∑ j : Fin s.d, s.hs s.rho (s.proj a j) • s.proj a j) -
        ∑ a : Fin (s.d + 1), ∑ j : Fin s.d, ((s.d : ℝ) + 1)⁻¹ • s.proj a j := by
    simp only [sub_smul, Finset.sum_sub_distrib]
  have hconst : (∑ a : Fin (s.d + 1), ∑ j : Fin s.d, ((s.d : ℝ) + 1)⁻¹ • s.proj a j) =
      s.one := by
    simp_rw [← Finset.smul_sum]
    rw [hcomp, smul_smul, inv_mul_cancel₀ hc, one_smul]
  calc
    s.rho = ∑ a : Fin (s.d + 1), ∑ j : Fin s.d,
        (s.hs s.rho (s.proj a j) - ((s.d : ℝ) + 1)⁻¹) • s.proj a j := hdecomp
    _ = (∑ a : Fin (s.d + 1), ∑ j : Fin s.d, s.hs s.rho (s.proj a j) • s.proj a j) -
          ∑ a : Fin (s.d + 1), ∑ j : Fin s.d, ((s.d : ℝ) + 1)⁻¹ • s.proj a j := hsplit
    _ = (∑ a : Fin (s.d + 1), ∑ j : Fin s.d, s.hs s.rho (s.proj a j) • s.proj a j) -
          s.one := by rw [hconst]

/-- Purity sum rule of Eq. (10): `∑_{a,j} p_{a,j}² = Tr ρ̄² + 1`. -/
public theorem purity_sum_rule (s : MUBData V) (hv : s.IsValid) :
    (∑ a, ∑ j, (s.prob a j) ^ 2) = s.hs s.rho s.rho + 1 := by
  have htr : s.hs s.rho s.one = 1 := hv.2.2.1
  have hρ : s.rho =
      (∑ a, ∑ j, s.hs s.rho (s.proj a j) • s.proj a j) - s.one := by
    simpa only [MUBData.prob] using reconstruction s hv
  have h1 : s.hs s.rho s.rho =
      s.hs s.rho ((∑ a, ∑ j, s.hs s.rho (s.proj a j) • s.proj a j) - s.one) :=
    congrArg (fun y => s.hs s.rho y) hρ
  have h2 : s.hs s.rho ((∑ a, ∑ j, s.hs s.rho (s.proj a j) • s.proj a j) - s.one) =
      (∑ a, ∑ j, s.hs s.rho (s.proj a j) * s.hs s.rho (s.proj a j)) - 1 := by
    rw [map_sub, hs_sum_smul₂, htr]
  have h3 : s.hs s.rho s.rho =
      (∑ a, ∑ j, s.hs s.rho (s.proj a j) * s.hs s.rho (s.proj a j)) - 1 := by
    rw [h1, h2]
  have h4 : (∑ a, ∑ j, s.hs s.rho (s.proj a j) * s.hs s.rho (s.proj a j)) =
      ∑ a, ∑ j, (s.prob a j) ^ 2 := by
    simp only [MUBData.prob, sq]
  linarith [h3, h4]

/-- Eqs. (1) and (3): the Brukner–Zeilinger total lack of information
`E = ∑_{a,j} p_{a,j}(1 - p_{a,j})` equals `d - Tr ρ̄²`. -/
public theorem total_lack_of_information (s : MUBData V) (hv : s.IsValid) :
    (∑ a, ∑ j, s.prob a j * (1 - s.prob a j)) = (s.d : ℝ) - s.hs s.rho s.rho := by
  have hpt : (∑ a, ∑ j, s.prob a j * (1 - s.prob a j)) =
      (∑ a, ∑ j, s.prob a j) - ∑ a, ∑ j, (s.prob a j) ^ 2 := by
    simp only [mul_sub, mul_one, sq, Finset.sum_sub_distrib]
  rw [hpt, sum_prob s hv, purity_sum_rule s hv]
  ring

/-- Brukner–Zeilinger invariant information:
`∑_{a,j} (p_{a,j} - 1/d)² = Tr ρ̄² - 1/d`. -/
public theorem invariant_information (s : MUBData V) (hv : s.IsValid) :
    (∑ a, ∑ j, (s.prob a j - (s.d : ℝ)⁻¹) ^ 2) =
      s.hs s.rho s.rho - (s.d : ℝ)⁻¹ := by
  have h3 := sum_sq_sub_const (ι := Fin (s.d + 1)) (κ := Fin s.d)
    (p := fun a j => s.prob a j) (c := (s.d : ℝ)⁻¹)
  rw [h3, sum_prob s hv, purity_sum_rule s hv]
  simp only [Fintype.card_fin]
  have hd : (s.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hv.1)
  push_cast
  field_simp [hd]
  ring

end

end QatlibQuantumMeasurement.Papers.RehacekInv01
