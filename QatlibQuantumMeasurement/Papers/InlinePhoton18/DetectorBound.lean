module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic

/-! # The necessary click-detector bound in arXiv:1808.05038v1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.InlinePhoton18

/-- A coincidence row is indexed by the unordered choice of `N` distinct detectors. -/
abbrev Coincidence (M N : ℕ) := { s : Finset (Fin M) // s.card = N }

/-- The number of independent real parameters `S` used by the source's Eq. (4). -/
def parameterCount (N : ℕ) : ℕ := (N + 3).choose N

/-- The coincidence index has exactly the source count `P = choose M N`. -/
theorem card_coincidence (M N : ℕ) : Fintype.card (Coincidence M N) = M.choose N := by
  simp

private theorem choose_lt_choose_of_pos {M N K : ℕ} (hN : 0 < N)
    (hK : N ≤ K) (hMK : M < K) : M.choose N < K.choose N := by
  by_cases hMN : N ≤ M
  · cases N with
    | zero => omega
    | succ n =>
      have hpos : 0 < M.choose n := Nat.choose_pos (by omega)
      have hstep : M.choose (n + 1) < (M + 1).choose (n + 1) := by
        change M.choose n.succ < M.succ.choose n.succ
        rw [Nat.choose_succ_succ]
        omega
      exact hstep.trans_le (Nat.choose_le_choose _ (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.choose_pos hK

/-- For a positive photon number, the source row-count condition is equivalent to Eq. (5). -/
theorem parameterCount_le_card_iff {M N : ℕ} (hN : 0 < N) :
    parameterCount N ≤ Fintype.card (Coincidence M N) ↔ N + 3 ≤ M := by
  rw [card_coincidence, parameterCount]
  constructor
  · intro h
    by_contra! hlt
    exact (choose_lt_choose_of_pos hN (by omega) hlt).not_ge h
  · exact Nat.choose_le_choose N

/-- An injective source-shaped linear map from Eq. (4) needs at least `N + 3` detectors. -/
theorem detector_bound {M N : ℕ} (hN : 0 < N)
    (B : Matrix (Coincidence M N) (Fin (parameterCount N)) ℝ)
    (reconstructs : Function.Injective B.mulVecLin) : N + 3 ≤ M := by
  apply (parameterCount_le_card_iff hN).mp
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective reconstructs

end QatlibQuantumMeasurement.Papers.InlinePhoton18
