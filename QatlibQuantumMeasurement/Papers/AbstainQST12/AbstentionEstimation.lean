module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumMeasurement.Papers.AbstainQST12

/-! ## Average fidelity of a state-estimation protocol (Eqs. (3) and (4)) -/

/-- Eq. (4): average fidelity `F = ∑ χ, f χ * p χ` of a protocol with discrete
outcomes `χ`, where `f χ` is the squared overlap of Eq. (3) and `p χ` the Born
probability of outcome `χ`. -/
public def averageFidelity {ι : Type*} [Fintype ι] (f p : ι → ℝ) : ℝ :=
  ∑ χ, f χ * p χ

/-- Eq. (4): an average of fidelities with nonnegative Born weights is nonnegative. -/
public theorem averageFidelity_nonneg {ι : Type*} [Fintype ι] (f p : ι → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) (hp : ∀ χ, 0 ≤ p χ) : 0 ≤ averageFidelity f p := by
  unfold averageFidelity
  exact Finset.sum_nonneg (fun χ _ => mul_nonneg (hf χ) (hp χ))

/-- Eq. (4): if all fidelities are at most one and the Born probabilities sum to
one, the average fidelity is at most one. -/
public theorem averageFidelity_le_one {ι : Type*} [Fintype ι] (f p : ι → ℝ)
    (hf : ∀ χ, f χ ≤ 1) (hp : ∀ χ, 0 ≤ p χ) (hsum : ∑ χ, p χ = 1) :
    averageFidelity f p ≤ 1 := by
  have h : averageFidelity f p ≤ ∑ χ, p χ := by
    unfold averageFidelity
    exact Finset.sum_le_sum (fun χ _ => by nlinarith [hf χ, hp χ])
  rw [← hsum]
  exact h

/-! ## The noise-free benchmark (Eqs. (5) and (7)) -/

/-- Eq. (5): optimal average fidelity `F = (N+1)/(N+2)` for `N` copies of a pure
qubit state. -/
public noncomputable def pureOptimalFidelity (N : ℕ) : ℝ :=
  ((N : ℝ) + 1) / ((N : ℝ) + 2)

/-- Eq. (5): the closed form `F = (N+1)/(N+2)` equals `1 - 1/(N+2)`. -/
public theorem pureOptimalFidelity_eq_one_sub (N : ℕ) :
    pureOptimalFidelity N = 1 - 1 / ((N : ℝ) + 2) := by
  unfold pureOptimalFidelity
  have h : ((N : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h]
  ring

/-- Eq. (5): the optimal pure-state fidelity is strictly positive. -/
public theorem pureOptimalFidelity_pos (N : ℕ) : 0 < pureOptimalFidelity N := by
  unfold pureOptimalFidelity
  exact div_pos (by positivity) (by positivity)

/-- Eq. (5): the optimal pure-state fidelity is strictly below one. -/
public theorem pureOptimalFidelity_lt_one (N : ℕ) : pureOptimalFidelity N < 1 := by
  unfold pureOptimalFidelity
  have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  rw [div_lt_one h2]
  linarith

/-- Eq. (7): for total angular momentum `J` the pure-state fidelity takes the form
`(1/2) * (1 + J/(J+1)) = (J + 1/2)/(J + 1)`. -/
public theorem eq7_half_one_add (J : ℝ) (hJ : J + 1 ≠ 0) :
    (1 / 2) * (1 + J / (J + 1)) = (J + 1 / 2) / (J + 1) := by
  field_simp
  ring

/-- Eq. (7): with `J = N/2` the form `(1/2) * (1 + ΔJ)` is the pure-state optimal
fidelity `(N+1)/(N+2)` of Eq. (5). -/
public theorem pureOptimalFidelity_eq_half_one_add_deltaJ (N : ℕ) :
    pureOptimalFidelity N =
      (1 / 2) * (1 + ((N : ℝ) / 2) / ((N : ℝ) / 2 + 1)) := by
  have hJ : (N : ℝ) / 2 + 1 ≠ 0 := by positivity
  rw [eq7_half_one_add ((N : ℝ) / 2) hJ]
  unfold pureOptimalFidelity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ## Depolarizing noise (Eqs. (2) and (10)) -/

/-- Eq. (2): visibility `r = 1 - (4/3) η` of the depolarized input state. -/
public noncomputable def visibility (eta : ℝ) : ℝ := 1 - (4 / 3) * eta

/-- Eq. (2): for noise strength `0 ≤ η ≤ 3/4` the visibility is nonnegative. -/
public theorem visibility_nonneg {eta : ℝ} (_h0 : 0 ≤ eta) (h1 : eta ≤ 3 / 4) :
    0 ≤ visibility eta := by
  unfold visibility
  linarith

/-- Eq. (2): the visibility is at most one. -/
public theorem visibility_le_one {eta : ℝ} (h0 : 0 ≤ eta) : visibility eta ≤ 1 := by
  unfold visibility
  nlinarith [h0]

/-- Eq. (10): the ratio `R = (1 + r)/(1 - r)` weighting total-angular-momentum
blocks. -/
public noncomputable def Rparam (r : ℝ) : ℝ := (1 + r) / (1 - r)

/-- Eq. (10): for `0 < r < 1` the ratio `R` is strictly larger than one. -/
public theorem Rparam_gt_one {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 1 < Rparam r := by
  unfold Rparam
  have h : 0 < 1 - r := by linarith
  rw [lt_div_iff₀ h]
  linarith

/-! ## Block probabilities and the total fidelity (Eqs. (13) and (16)) -/

/-- Eq. (13): the weight `((1 - r^2)/4)^J` of the maximally stretched
total-angular-momentum block. -/
public noncomputable def blockWeight (r : ℝ) (J : ℕ) : ℝ := ((1 - r ^ 2) / 4) ^ J

/-- Eq. (13): for `|r| ≤ 1` the block weight is nonnegative. -/
public theorem blockWeight_nonneg {r : ℝ} (J : ℕ) (hr : |r| ≤ 1) :
    0 ≤ blockWeight r J := by
  unfold blockWeight
  apply pow_nonneg
  apply div_nonneg
  · have hr' : -1 ≤ r ∧ r ≤ 1 := abs_le.mp hr
    nlinarith [hr'.1, hr'.2]
  · norm_num

/-- Eq. (16): total fidelity `F = (1/2) * (1 + ∑ j, p j * Δ j)` obtained by summing
the covariant per-block contributions, with `p j` the block probability and `Δ j` the
block fidelity gain. -/
public noncomputable def blockFidelity {ι : Type*} [Fintype ι] (p Delta : ι → ℝ) : ℝ :=
  (1 / 2) * (1 + ∑ j, p j * Delta j)

/-- Eq. (16): if the block probabilities sum to one and every gain satisfies
`Δ j ≤ 1`, the total fidelity is at most one. -/
public theorem blockFidelity_le_one {ι : Type*} [Fintype ι] (p Delta : ι → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) (hD : ∀ j, Delta j ≤ 1) :
    blockFidelity p Delta ≤ 1 := by
  unfold blockFidelity
  have h : ∑ j, p j * Delta j ≤ ∑ j, p j :=
    Finset.sum_le_sum (fun j _ => by nlinarith [hp j, hD j])
  rw [hsum] at h
  linarith

/-- Eq. (16): if all fidelity gains are nonnegative, the total fidelity is at least
`1/2`. -/
public theorem blockFidelity_ge_half {ι : Type*} [Fintype ι] (p Delta : ι → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hD : ∀ j, 0 ≤ Delta j) :
    (1 / 2) ≤ blockFidelity p Delta := by
  unfold blockFidelity
  have h : 0 ≤ ∑ j, p j * Delta j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hp j) (hD j))
  linarith

/-- Eq. (16) with a single block of weight one reproduces Eq. (7):
`F = (1/2) * (1 + Δ)`. -/
public theorem blockFidelity_single (Delta : ℝ) :
    blockFidelity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Delta) =
      (1 / 2) * (1 + Delta) := by
  unfold blockFidelity
  simp

/-! ## Estimation with abstention (Eqs. (20) and (21)) -/

/-- Eq. (20): POVM completeness with the abstention operator, written for the total
conclusive weight `∑ χ, tr[Πχ τ]` and the abstention weight `tr[Π0 τ]`. -/
public def povmComplete (sumPi Pi0 : ℝ) : Prop := sumPi + Pi0 = 1

/-- Eq. (21): the acceptance rate `Q̄ = 1 - Q` complementary to the abstention rate
`Q = ∫ dn tr[Π0 τ(n)]`. -/
public def acceptanceRate (Q : ℝ) : ℝ := 1 - Q

/-- Eq. (21): acceptance and abstention rates add up to one. -/
public theorem acceptanceRate_add (Q : ℝ) : acceptanceRate Q + Q = 1 := by
  unfold acceptanceRate
  ring

/-- Eq. (21): an abstention rate of at most one gives a nonnegative acceptance rate. -/
public theorem acceptanceRate_nonneg {Q : ℝ} (h : Q ≤ 1) : 0 ≤ acceptanceRate Q := by
  unfold acceptanceRate
  linarith

/-- Eq. (21): a nonnegative abstention rate gives an acceptance rate of at most one. -/
public theorem acceptanceRate_le_one {Q : ℝ} (h : 0 ≤ Q) : acceptanceRate Q ≤ 1 := by
  unfold acceptanceRate
  linarith

/-- Eq. (20) together with Eq. (21): a complete POVM with abstention weight `Π0` has
conclusive weight equal to the acceptance rate. -/
public theorem acceptanceRate_eq_of_complete {sumPi Pi0 : ℝ}
    (h : povmComplete sumPi Pi0) : sumPi = acceptanceRate Pi0 := by
  unfold povmComplete at h
  unfold acceptanceRate
  linarith

/-- Eq. (21): the average fidelity `F` of Eq. (4) and the conditional fidelity `F_c`
of the conclusive outcomes satisfy `F = Q̄ * F_c` with `Q̄ = 1 - Q`, hence `F ≤ F_c`:
conditioning on non-abstention can only increase the fidelity (Section 3). -/
public theorem condFidelity_ge_average {Q F fc : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hF : F = acceptanceRate Q * fc) (hfc : 0 ≤ fc) :
    F ≤ fc := by
  have hp0 : 0 ≤ acceptanceRate Q := acceptanceRate_nonneg hQ1
  have hp1 : acceptanceRate Q ≤ 1 := acceptanceRate_le_one hQ0
  have h : acceptanceRate Q * fc ≤ 1 * fc := mul_le_mul_of_nonneg_right hp1 hfc
  linarith

/-- Eq. (21): the average fidelity with abstention is bounded by the acceptance rate,
`F ≤ Q̄`, so abstaining puts a linear cap on the average fidelity. -/
public theorem averageFidelity_le_acceptanceRate {Q F fc : ℝ}
    (hQ1 : Q ≤ 1) (hF : F = acceptanceRate Q * fc) (hfc : fc ≤ 1) :
    F ≤ acceptanceRate Q := by
  have hp0 : 0 ≤ acceptanceRate Q := acceptanceRate_nonneg hQ1
  have h : acceptanceRate Q * fc ≤ acceptanceRate Q * 1 :=
    mul_le_mul_of_nonneg_left hfc hp0
  linarith

/-- Section 3.1: for a fixed average fidelity `F0`, a larger conditional fidelity
forces a smaller acceptance rate: from `F0 = p1 * f1 = p2 * f2` and `f1 ≤ f2` one
gets `p2 ≤ p1`. This is the success-probability vs fidelity trade-off. -/
public theorem acceptanceRate_antitone_of_condFidelity {F0 p1 p2 f1 f2 : ℝ}
    (h1 : F0 = p1 * f1) (h2 : F0 = p2 * f2) (hp : 0 < p1) (hf : 0 < f1) (hle : f1 ≤ f2) :
    p2 ≤ p1 := by
  have hf2 : 0 < f2 := lt_of_lt_of_le hf hle
  have h : p2 * f2 ≤ p1 * f2 := by
    calc p2 * f2 = F0 := h2.symm
      _ = p1 * f1 := h1
      _ ≤ p1 * f2 := mul_le_mul_of_nonneg_left hle (le_of_lt hp)
  exact le_of_mul_le_mul_right h hf2

/-- Section 3.1: to reach conditional fidelity at least `f0` while keeping the
average fidelity `F = p * F_c` below `Fmax`, the acceptance rate obeys
`p ≤ Fmax / f0`. -/
public theorem acceptanceRate_le_div_of_target {p fc Fmax f0 : ℝ}
    (hp : 0 < p) (hf0 : 0 < f0) (hfc : f0 ≤ fc) (hF : p * fc ≤ Fmax) :
    p ≤ Fmax / f0 := by
  rw [le_div_iff₀ hf0]
  have h : p * f0 ≤ p * fc := mul_le_mul_of_nonneg_left hfc (le_of_lt hp)
  linarith

/-- Section 3: if a protocol matches the average fidelity `Fdet > 0` of the best
deterministic (no-abstention) protocol, `Fdet = p * F_c`, and abstains with positive
probability (`p < 1`), then its conditional fidelity strictly exceeds `Fdet`:
abstention beats the noisy deterministic bound. -/
public theorem condFidelity_gt_deterministic {Fdet p fc : ℝ}
    (hF : 0 < Fdet) (hp0 : 0 < p) (hp1 : p < 1) (havg : Fdet = p * fc) :
    Fdet < fc := by
  have hpc : 0 < p * fc := by
    rw [← havg]
    exact hF
  have hfc : 0 < fc := pos_of_mul_pos_right hpc (le_of_lt hp0)
  have h : p * fc < 1 * fc := mul_lt_mul_of_pos_right hp1 hfc
  linarith

/-- Section 3: the gain of the previous theorem stated with the abstention rate:
a protocol with `0 < Q < 1` that matches `Fdet` achieves `Fdet < F_c`. -/
public theorem condFidelity_gt_deterministic_of_abstention {Q Fdet fc : ℝ}
    (hF : 0 < Fdet) (hQ0 : 0 < Q) (hQ1 : Q < 1)
    (havg : Fdet = acceptanceRate Q * fc) : Fdet < fc := by
  have hp0 : 0 < acceptanceRate Q := by
    unfold acceptanceRate
    linarith
  have hp1 : acceptanceRate Q < 1 := by
    unfold acceptanceRate
    linarith
  exact condFidelity_gt_deterministic hF hp0 hp1 havg

end QatlibQuantumMeasurement.Papers.AbstainQST12

end
