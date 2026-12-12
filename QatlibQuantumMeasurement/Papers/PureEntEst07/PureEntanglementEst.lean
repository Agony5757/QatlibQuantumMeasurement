module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

open scoped ComplexOrder
open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.PureEntEst07

@[expose] public section

/-! ## Average fidelity of a state-estimation strategy (Eq. (1)) -/

/-- The average fidelity `f = ∑ i, ∑ x, p i * tr(Ψ'_i M_x) * tr(φ_x Ψ_i)` of
Eq. (1), where `A i x = tr(Ψ'_i M_x)` is the outcome probability on the encoded
state `Ψ'_i` and `B i x = tr(φ_x Ψ_i)` is the overlap of the guess `φ_x` with
the source state `Ψ_i`. -/
public noncomputable def averageFidelity {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (p : ι → ℝ) (A : ι → ξ → ℝ) (B : ι → ξ → ℝ) : ℝ :=
  ∑ i, ∑ x, p i * A i x * B i x

/-- Eq. (1), lower bound: with `p i ≥ 0`, `A i x ≥ 0` and `B i x ≥ 0`, the
average fidelity satisfies `0 ≤ f`. -/
public theorem averageFidelity_nonneg {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (p : ι → ℝ) (A : ι → ξ → ℝ) (B : ι → ξ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hA : ∀ i x, 0 ≤ A i x) (hB : ∀ i x, 0 ≤ B i x) :
    0 ≤ averageFidelity p A B := by
  unfold averageFidelity
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hp i) (hA i x)) (hB i x)

/-- Eq. (1), upper bound: if `∑ i, p i = 1`, if the POVM is complete
(`∑ x, A i x = 1` with `A i x ≥ 0`), and if the pure-state overlaps satisfy
`B i x ≤ 1`, then `f ≤ 1`. -/
public theorem averageFidelity_le_one {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (p : ι → ℝ) (A : ι → ξ → ℝ) (B : ι → ξ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hA : ∀ i x, 0 ≤ A i x) (hA1 : ∀ i, ∑ x, A i x = 1)
    (hB : ∀ i x, B i x ≤ 1) :
    averageFidelity p A B ≤ 1 := by
  have hstep : ∀ i, ∑ x, p i * A i x * B i x ≤ p i := by
    intro i
    calc ∑ x, p i * A i x * B i x
        ≤ ∑ x, p i * A i x * 1 := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact mul_le_mul_of_nonneg_left (hB i x) (mul_nonneg (hp i) (hA i x))
      _ = p i * ∑ x, A i x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ = p i := by rw [hA1 i, mul_one]
  calc averageFidelity p A B
      = ∑ i, ∑ x, p i * A i x * B i x := rfl
    _ ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => hstep i
    _ = 1 := hp1

/-! ## Optimal fidelity as a least upper bound (Eq. (4)) -/

/-- Eq. (4): `F` is the optimal fidelity for the strategy set `Strat` when it is
the least upper bound of the strategy fidelities `fid s`. -/
public def IsOptimalFidelity {S : Type*} (fid : S → ℝ) (Strat : Set S) (F : ℝ) : Prop :=
  (∀ s ∈ Strat, fid s ≤ F) ∧ ∀ C : ℝ, (∀ s ∈ Strat, fid s ≤ C) → F ≤ C

/-- Eq. (4): every strategy value `tr(Λ_AB ρ_AB)` is bounded by `F`. -/
public theorem optimalFidelity_upper_bound {S : Type*} (fid : S → ℝ) {Strat : Set S}
    {F : ℝ} (hF : IsOptimalFidelity fid Strat F) {s : S} (hs : s ∈ Strat) :
    fid s ≤ F := by
  unfold IsOptimalFidelity at hF
  exact hF.1 s hs

/-- Eq. (4): `F` is the least upper bound, so any uniform upper bound `B` of the
strategy fidelities satisfies `F ≤ B`. -/
public theorem optimalFidelity_le_of_forall_le {S : Type*} (fid : S → ℝ) {Strat : Set S}
    {F B : ℝ} (hF : IsOptimalFidelity fid Strat F) (hB : ∀ s ∈ Strat, fid s ≤ B) :
    F ≤ B := by
  unfold IsOptimalFidelity at hF
  exact hF.2 B hB

/-- Eqs. (7) and (11): if the strategy set `A` is contained in `B`, then the
optimal fidelity over `A` is at most the optimal fidelity over `B`. -/
public theorem optimalFidelity_le_of_subset {S : Type*} (fid : S → ℝ) {A B : Set S}
    (hsub : A ⊆ B) {FA FB : ℝ} (hA : IsOptimalFidelity fid A FA)
    (hB : IsOptimalFidelity fid B FB) : FA ≤ FB := by
  unfold IsOptimalFidelity at hA hB
  exact hA.2 FB fun s hs => hB.1 s (hsub hs)

/-! ## The trace-pairing form of the fidelity (Eq. (3)) -/

/-- Entrywise Kronecker product `A ⊗ B` of matrices, indexed by the product
type. -/
public noncomputable def kron {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- Eq. (3): the trace of a product of tensor factors factorizes,
`tr((A ⊗ B)(C ⊗ D)) = tr(A C) · tr(B D)`, which turns `tr(ρ_AB Λ_AB)` with
`ρ_AB = ∑ i, p i • Ψ'_i ⊗ Ψ_i` and `Λ_AB = ∑ x, M_x ⊗ φ_x` into the double
sum of Eq. (1). -/
public theorem trace_kron_mul {m n : Type*} [Fintype m] [Fintype n]
    (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) :
    Matrix.trace (kron A B * kron C D) =
      Matrix.trace (A * C) * Matrix.trace (B * D) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kron, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-! ## Trace normalizations for the isotropic family (Eq. (5)) -/

/-- Eq. (5): the identity on `ℂ^d ⊗ ℂ^d` has trace `d²`, the first term of the
normalization `tr(I + V) = d² + d`. -/
public theorem trace_one_composite (d : ℕ) :
    Matrix.trace (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = (d : ℂ) * (d : ℂ) := by
  rw [Matrix.trace_one]
  simp [Fintype.card_prod]

/-- Eq. (5): using `tr I = d²` and `tr V = d`, the isotropic state
`ρ_AB = (I + V)/(d(d+1))` has trace `(d² + d)/(d(d+1)) = 1`. -/
public theorem isotropicState_trace_normalization (d : ℕ) (hd : 1 ≤ d) :
    ((d : ℝ) ^ 2 + (d : ℝ)) / ((d : ℝ) * ((d : ℝ) + 1)) = 1 := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hden : (d : ℝ) * ((d : ℝ) + 1) ≠ 0 := mul_ne_zero hd0 hd1
  field_simp [hden]

/-! ## The isotropic (Werner) fidelity (Eq. (6)) -/

/-- Eq. (6): the fidelity `tr(ρ_AB Λ_AB)` for the isotropic state
`ρ_AB = (I + V)/(d(d+1))` of Eq. (5) and the Werner operator
`Λ_AB = ((d-t)I + (dt-1)V)/(d²-1)`, expanded with `tr(I⊗I) = d²`, `tr V = d`
and `tr(V²) = d²`. -/
public noncomputable def wernerFidelity (d : ℕ) (t : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * ((d : ℝ) - t) + (d : ℝ) * ((d : ℝ) * t - 1)
      + (d : ℝ) * ((d : ℝ) - t) + (d : ℝ) ^ 2 * ((d : ℝ) * t - 1))
    / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) ^ 2 - 1))

/-- Eq. (6): the expanded trace equals `(1 + t)/(d + 1)` for `d ≥ 2`. -/
public theorem wernerFidelity_eq (d : ℕ) (t : ℝ) (hd : 2 ≤ d) :
    wernerFidelity d t = (1 + t) / ((d : ℝ) + 1) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hd2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have h3 : (0 : ℝ) < ((d : ℝ) - 1) * ((d : ℝ) + 1) := mul_pos h1 h2
    have h4 : (d : ℝ) ^ 2 - 1 = ((d : ℝ) - 1) * ((d : ℝ) + 1) := by ring
    rw [h4]
    exact ne_of_gt h3
  have hden : (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd0 hd1) hd2
  unfold wernerFidelity
  field_simp [hd0, hd1, hd2, hden]
  ring

/-- Eq. (6) at `t = 1`: the optimal fidelity of the isotropic family is
`F = 2/(d+1)`. -/
public theorem wernerFidelity_one (d : ℕ) (hd : 2 ≤ d) :
    wernerFidelity d 1 = 2 / ((d : ℝ) + 1) := by
  rw [wernerFidelity_eq d 1 hd]
  norm_num

/-- Eq. (6): the fidelity `(1 + t)/(d + 1)` is nonnegative for `t ≥ -1`. -/
public theorem wernerFidelity_nonneg (d : ℕ) (t : ℝ) (hd : 2 ≤ d) (ht : -1 ≤ t) :
    0 ≤ wernerFidelity d t := by
  rw [wernerFidelity_eq d t hd]
  apply div_nonneg
  · linarith
  · have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith

/-- Eq. (6): the fidelity `(1 + t)/(d + 1)` is maximal at `t = 1`; for every
`t ≤ 1` it is bounded by `2/(d+1)`. -/
public theorem wernerFidelity_le_two_div (d : ℕ) (t : ℝ) (hd : 2 ≤ d) (ht : t ≤ 1) :
    wernerFidelity d t ≤ 2 / ((d : ℝ) + 1) := by
  rw [wernerFidelity_eq d t hd]
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (le_of_lt hp))

/-! ## The PPT symmetric extension hierarchy (Eq. (7), Proposition 1) -/

/-- Eq. (7) / Proposition 1: the sets `S^(n)` of operators admitting a PPT
symmetric extension to `n` copies of party A are nested, `S^(m) ⊆ S^(n)`
whenever `n ≤ m`. -/
public theorem pptExtension_subset_of_le {α : Type*} (Sext : ℕ → Set α)
    (hstep : ∀ n, Sext (n + 1) ⊆ Sext n) :
    ∀ n m : ℕ, n ≤ m → Sext m ⊆ Sext n := by
  intro n m hnm
  induction hnm with
  | refl => exact fun x hx => hx
  | step h ih => exact (hstep _).trans ih

/-- Eq. (7) / Proposition 1: since the separable set is contained in every
`S^(n)`, each PPT bound dominates the optimal fidelity, `F ≤ F^(n)`. -/
public theorem globalFidelity_le_pptBound {S : Type*} (fid : S → ℝ) {Sep Sext : Set S}
    (hsub : Sep ⊆ Sext) {F Fn : ℝ} (hF : IsOptimalFidelity fid Sep F)
    (hFn : IsOptimalFidelity fid Sext Fn) : F ≤ Fn :=
  optimalFidelity_le_of_subset fid hsub hF hFn

/-- Eq. (7) / Proposition 1: the PPT bounds are antitone, `F^(n+1) ≤ F^(n)`. -/
public theorem pptBound_antitone {S : Type*} (fid : S → ℝ) (Sext : ℕ → Set S)
    (hstep : ∀ n, Sext (n + 1) ⊆ Sext n) {F : ℕ → ℝ}
    (hF : ∀ n, IsOptimalFidelity fid (Sext n) (F n)) (n : ℕ) :
    F (n + 1) ≤ F n :=
  optimalFidelity_le_of_subset fid (hstep n) (hF (n + 1)) (hF n)

/-! ## Local versus separable fidelity (Eq. (11), Proposition 2) -/

/-- Eq. (11) / Proposition 2: every LOCC POVM is separable, so the separable
fidelity `FS` bounds the local fidelity `FL`, `FL ≤ FS`. -/
public theorem localFidelity_le_separableFidelity {S : Type*} (fid : S → ℝ)
    {LOCC Sep : Set S} (hsub : LOCC ⊆ Sep) {FL FS : ℝ}
    (hL : IsOptimalFidelity fid LOCC FL) (hS : IsOptimalFidelity fid Sep FS) :
    FL ≤ FS :=
  optimalFidelity_le_of_subset fid hsub hL hS

/-- Eq. (11) / Proposition 2: the separable hierarchy dominates the local
fidelity, `FL ≤ FS^(n)` and `FS^(n+1) ≤ FS^(n)`. -/
public theorem separableHierarchy_bounds_local {S : Type*} (fid : S → ℝ)
    (LOCC : Set S) (Sep : ℕ → Set S) (F : ℕ → ℝ) (FL : ℝ)
    (hsub : ∀ n, LOCC ⊆ Sep n) (hstep : ∀ n, Sep (n + 1) ⊆ Sep n)
    (hF : ∀ n, IsOptimalFidelity fid (Sep n) (F n)) (hL : IsOptimalFidelity fid LOCC FL) :
    (∀ n, FL ≤ F n) ∧ ∀ n, F (n + 1) ≤ F n := by
  constructor
  · intro n
    exact optimalFidelity_le_of_subset fid (hsub n) hL (hF n)
  · intro n
    exact optimalFidelity_le_of_subset fid (hstep n) (hF (n + 1)) (hF n)

/-- Eqs. (2), (4) and (11): LOCC strategies are separable and separable
strategies are arbitrary strategies, hence `FL ≤ FS ≤ F`. -/
public theorem local_le_separable_le_global {S : Type*} (fid : S → ℝ)
    {LOCC Sep All : Set S} (hLS : LOCC ⊆ Sep) (hSA : Sep ⊆ All) {FL FS F : ℝ}
    (hL : IsOptimalFidelity fid LOCC FL) (hS : IsOptimalFidelity fid Sep FS)
    (hAll : IsOptimalFidelity fid All F) : FL ≤ FS ∧ FS ≤ F :=
  ⟨optimalFidelity_le_of_subset fid hLS hL hS,
    optimalFidelity_le_of_subset fid hSA hS hAll⟩

/-! ## The Bell-state example (Eqs. (12)-(16)) -/

/-- Eq. (16): the dual objective `f̄ = ∑_{i=1}^4 max(λ/2, p_i - λ/2)` for four
Bell-state probabilities and the symmetric ansatz `λ_1 = ⋯ = λ_4 = lam`. -/
public noncomputable def bellDualObjective (pa pb pc pd lam : ℝ) : ℝ :=
  max (lam / 2) (pa - lam / 2) + max (lam / 2) (pb - lam / 2)
    + max (lam / 2) (pc - lam / 2) + max (lam / 2) (pd - lam / 2)

/-- Eq. (16): the dual constraints `muA ≥ p_a - λ/2`, `muB ≥ p_b - λ/2`,
`muC ≥ λ/2` and `muD ≥ λ/2` imply `f̄ = ∑ mu_i ≥ p_a + p_b`. -/
public theorem bellDualCertificate (pa pb _pc _pd lam muA muB muC muD : ℝ)
    (hA : pa - lam / 2 ≤ muA) (hB : pb - lam / 2 ≤ muB)
    (hC : lam / 2 ≤ muC) (hD : lam / 2 ≤ muD) :
    pa + pb ≤ muA + muB + muC + muD := by
  linarith

/-- Eq. (16): every value of the dual objective is bounded below by `p_a + p_b`,
since each `max` dominates the corresponding constraint term. -/
public theorem bellDualObjective_ge_two (pa pb pc pd lam : ℝ) :
    pa + pb ≤ bellDualObjective pa pb pc pd lam := by
  unfold bellDualObjective
  have h1 : pa - lam / 2 ≤ max (lam / 2) (pa - lam / 2) := le_max_right _ _
  have h2 : pb - lam / 2 ≤ max (lam / 2) (pb - lam / 2) := le_max_right _ _
  have h3 : lam / 2 ≤ max (lam / 2) (pc - lam / 2) := le_max_left _ _
  have h4 : lam / 2 ≤ max (lam / 2) (pd - lam / 2) := le_max_left _ _
  linarith

/-- Eq. (16): with ordered probabilities `p_a ≥ p_b ≥ p_c ≥ p_d`, the guess
`λ = p_c` gives `f̄ = p_a + p_b`, hence `FL ≤ FS ≤ p_a + p_b`. -/
public theorem bellDualObjective_at_pc (pa pb pc pd : ℝ)
    (hab : pb ≤ pa) (hbc : pc ≤ pb) (hcd : pd ≤ pc) :
    bellDualObjective pa pb pc pd pc = pa + pb := by
  have ha : max (pc / 2) (pa - pc / 2) = pa - pc / 2 := by
    apply le_antisymm
    · apply max_le <;> linarith
    · exact le_max_right _ _
  have hb : max (pc / 2) (pb - pc / 2) = pb - pc / 2 := by
    apply le_antisymm
    · apply max_le <;> linarith
    · exact le_max_right _ _
  have hc : max (pc / 2) (pc - pc / 2) = pc / 2 := by
    apply le_antisymm
    · apply max_le <;> linarith
    · exact le_max_left _ _
  have hd : max (pc / 2) (pd - pc / 2) = pc / 2 := by
    apply le_antisymm
    · apply max_le <;> linarith
    · exact le_max_left _ _
  unfold bellDualObjective
  rw [ha, hb, hc, hd]
  ring

/-- Eq. (16): the minimum over `λ` of the dual objective is attained at
`λ = p_c` and equals `p_a + p_b`, yielding the bound `FL ≤ FS ≤ p_a + p_b` for
the Bell-state example. -/
public theorem bellDualObjective_min (pa pb pc pd : ℝ)
    (hab : pb ≤ pa) (hbc : pc ≤ pb) (hcd : pd ≤ pc) :
    bellDualObjective pa pb pc pd pc = pa + pb ∧
      ∀ lam, pa + pb ≤ bellDualObjective pa pb pc pd lam := by
  refine ⟨bellDualObjective_at_pc pa pb pc pd hab hbc hcd, ?_⟩
  intro lam
  exact bellDualObjective_ge_two pa pb pc pd lam

end

end QatlibQuantumMeasurement.Papers.PureEntEst07
