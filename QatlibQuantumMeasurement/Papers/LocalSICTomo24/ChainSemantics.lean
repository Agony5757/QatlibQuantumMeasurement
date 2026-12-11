module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.BornNormalize
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SICLaw
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.MultivarCR

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- Reindex the physical density to a fixed word length. This reindexing
changes only the type witness of each physical position. -/
def densityAtLength (S : List (SiteTensor I)) {N : ℕ} (h : S.length = N) : WordMatrix N :=
  (densityOperator S).submatrix (fun s i => s (Fin.cast h i)) (fun s i => s (Fin.cast h i))

/-- Reindexing preserves the physical trace. -/
theorem densityAtLength_trace (S : List (SiteTensor I)) {N : ℕ} (h : S.length = N) :
    (densityAtLength S h).trace = (densityOperator S).trace := by
  subst N
  rfl

/-- The reindexed Born trace is the actual ordered SIC outcome contraction. -/
theorem bornAtLength_eq_outcome (S : List (SiteTensor I)) {N : ℕ} (h : S.length = N)
    (w : Fin N → Fin 4) :
    (densityAtLength S h * wordEffect w).trace =
      (outcomeTransfer S (fun i => w (Fin.cast h i))).trace := by
  subst N
  exact born_eq_outcomeTrace S w

/-- The reindexed chain weight equals the normalized Born weight of the
same physical MPDO at the fixed word length. -/
theorem chainWeight_eq_bornAtLength (C : List (K → Bool → Matrix I I ℂ))
    {N : ℕ} (h : (C.map mpdoTensor).length = N)
    (hn : (densityOperator (C.map mpdoTensor)).trace.re ≠ 0) (w : Fin N → Fin 4) :
    chainWeight C (fun i => w (Fin.cast h i)) =
      sicBornWeight (densityAtLength (C.map mpdoTensor) h) w := by
  subst N
  change chainMass 1 (C.map mpdoTensor) w = sicBornWeight (densityOperator (C.map mpdoTensor)) w
  rw [chainMass_eq_joint _ _ _ (by rwa [prefixMass_eq_densityTrace]) (mpdo_wordMass_nonneg C),
    prefixMass_eq_densityTrace, wordMass_eq_outcomeTrace, Matrix.one_mul, ← born_eq_outcomeTrace]
  rfl

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
