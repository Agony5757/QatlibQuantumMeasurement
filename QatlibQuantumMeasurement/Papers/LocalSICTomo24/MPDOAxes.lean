module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.TensorDerivative

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix

/-- The physical label, Kraus index, matrix entry and real or imaginary
component identify a local MPDO coordinate. -/
abbrev KrausAxis (I K : Type*) := K × Bool × I × I × Bool

variable {N : ℕ} {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The local direction determined by a real coordinate of a Kraus site. -/
def krausDirection (a : KrausAxis I K) : K → Bool → Matrix I I ℂ :=
  krausCoordinate a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

/-- Affine real coordinates for all physical Kraus entries, based at the
specified family of sites. Each coordinate is a real displacement. -/
def krausChart (C : Fin N → K → Bool → Matrix I I ℂ)
    (θ : (Fin N × KrausAxis I K) → ℝ) (r : Fin N) (k : K) (s : Bool) : Matrix I I ℂ :=
  C r k s + ∑ a : KrausAxis I K, (θ (r, a) : ℂ) • krausDirection a k s

/-- The origin represents the specified physical Kraus family. -/
theorem krausChart_zero (C : Fin N → K → Bool → Matrix I I ℂ) :
    krausChart C 0 = C := by
  funext r k s
  simp [krausChart]

/-- Varying one coordinate in the physical chart changes exactly the selected
site, with all other Kraus sites held fixed. -/
theorem krausChart_update (C : Fin N → K → Bool → Matrix I I ℂ)
    (r : Fin N) (a : KrausAxis I K) (u : ℝ) :
    krausChart C (Function.update 0 (r, a) u) =
      Function.update C r (fun k s => C r k s + (u : ℂ) • krausDirection a k s) := by
  funext j k s
  by_cases hj : j = r
  · subst j
    rw [Function.update_self]
    unfold krausChart
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro z _ hz
      have hne : (r, z) ≠ (r, a) := fun h => hz (congrArg Prod.snd h)
      simp [Function.update_of_ne hne]
    · simp
  · rw [Function.update_of_ne hj]
    unfold krausChart
    have hne (z : KrausAxis I K) : (j, z) ≠ (r, a) := fun h => hj (congrArg Prod.fst h)
    simp [Function.update_of_ne (hne _)]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
