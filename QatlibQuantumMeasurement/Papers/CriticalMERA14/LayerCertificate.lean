module

public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.CriticalMERA14

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Half the actual matrix trace norm of the state difference,
the trace distance used in Eq. (39). -/
noncomputable def stateDistance (A B : Matrix n n ℂ) : ℝ := (A - B).traceNorm / 2

/-- The action of a layer's combined disentanglers and isometries before truncation.
The kept state is represented in the same padded ambient basis. -/
abbrev layerConjugation (U : Matrix.unitaryGroup n ℂ) :
    Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U

/-- Each layer consists of the forward unitary and the normalized state kept
after projecting away the discarded part. The output pulls the final state
back through the adjoints of the preceding layers. -/
def reconstructed (initial : Matrix n n ℂ) :
    List (Matrix.unitaryGroup n ℂ × Matrix n n ℂ) → Matrix n n ℂ
  | [] => initial
  | (U, kept) :: rest => (layerConjugation U).symm (reconstructed kept rest)

/-- The sum on the right of Eq. (A17), evaluating the distance between
each layer's pre-truncation state and its kept state. -/
def errorBudget (d : Matrix n n ℂ → Matrix n n ℂ → ℝ) (initial : Matrix n n ℂ) :
    List (Matrix.unitaryGroup n ℂ × Matrix n n ℂ) → ℝ
  | [] => 0
  | (U, kept) :: rest => d (layerConjugation U initial) kept + errorBudget d kept rest

/-- Lemma A.1 / Eq. (A17). The actual unitary-layer reconstruction is bounded
by the sum of its local state changes for any unitary-invariant distance. -/
theorem layer_distance_certificate (d : Matrix n n ℂ → Matrix n n ℂ → ℝ)
    (hSelf : ∀ A, d A A = 0)
    (hTriangle : ∀ A B C, d A C ≤ d A B + d B C)
    (hInvariant : ∀ U A B, d (layerConjugation U A) (layerConjugation U B) = d A B)
    (initial : Matrix n n ℂ) (layers : List (Matrix.unitaryGroup n ℂ × Matrix n n ℂ)) :
    d initial (reconstructed initial layers) ≤ errorBudget d initial layers := by
  induction layers generalizing initial with
  | nil => simp [reconstructed, errorBudget, hSelf]
  | cons layer rest ih =>
    obtain ⟨U, kept⟩ := layer
    rw [reconstructed, errorBudget]
    calc
      _ = d (layerConjugation U initial) (reconstructed kept rest) := by
        simpa only [StarAlgEquiv.apply_symm_apply] using
          (hInvariant U initial ((layerConjugation U).symm (reconstructed kept rest))).symm
      _ ≤ d (layerConjugation U initial) kept + d kept (reconstructed kept rest) :=
        hTriangle _ _ _
      _ ≤ _ := add_le_add (le_refl _) (ih kept)

/-- Trace distance itself gives the a posteriori MERA reconstruction bound
in Eq. (39), for any finite list of the actual unitary and truncation layers. -/
theorem trace_distance_certificate (initial : Matrix n n ℂ)
    (layers : List (Matrix.unitaryGroup n ℂ × Matrix n n ℂ)) :
    stateDistance initial (reconstructed initial layers) ≤ errorBudget stateDistance initial layers := by
  apply layer_distance_certificate
  · intro A
    simp [stateDistance]
  · intro A B C
    have h := Matrix.traceNorm_add_le (A - B) (B - C)
    rw [sub_add_sub_cancel] at h
    unfold stateDistance
    linarith
  · intro U A B
    unfold stateDistance
    rw [← map_sub]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    let V : @Matrix.unitaryGroup n (Classical.decEq n) _ ℂ _ _ :=
      ⟨U.val, (Subsingleton.elim (inferInstance : DecidableEq n) (Classical.decEq n)) ▸ U.property⟩
    have h := Matrix.traceNorm_unitary_conj (U := V) (A := A - B)
    change (U.val * (A - B) * U.valᴴ).traceNorm = (A - B).traceNorm at h
    rw [h]

end QatlibQuantumMeasurement.Papers.CriticalMERA14
