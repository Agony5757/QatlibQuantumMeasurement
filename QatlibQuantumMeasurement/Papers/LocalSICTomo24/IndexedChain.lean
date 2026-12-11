module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.BornPairing
public import Mathlib.Data.List.OfFn

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : Nat}

/-- Reindex `List.ofFn` along an equality of lengths. -/
private theorem ofFn_cast {α : Type*} {n m : Nat} (h : n = m) (f : Fin n → α) :
    List.ofFn (fun i : Fin m => f (Fin.cast h.symm i)) = List.ofFn f := by
  cases h
  simp

/-- Length-indexed product form of `densityTransfer`, using the nil/cons
recurrences of the existing physical-density transfer. -/
theorem densityTransfer_eq_prod_ofFn (l : List (SiteTensor I)) :
    ∀ z : Fin l.length → Bool × Bool,
      densityTransfer l z =
        (List.ofFn (fun r : Fin l.length => l.get r (z r).1 (z r).2)).prod := by
  induction l with
  | nil =>
      intro z
      simp [densityTransfer]
  | cons A rest ih =>
      intro z
      rw [show densityTransfer (A :: rest) z =
            A (z 0).1 (z 0).2 * densityTransfer rest (fun i => z i.succ) from rfl]
      rw [ih (fun i => z i.succ)]
      simp [List.ofFn_succ, List.prod_cons]
      rfl

/-- Length-indexed product form of `outcomeTransfer`, using the nil/cons
recurrences of the existing measured-word transfer. -/
theorem outcomeTransfer_eq_prod_ofFn (l : List (SiteTensor I)) :
    ∀ w : Fin l.length → Fin 4,
      outcomeTransfer l w =
        (List.ofFn (fun r : Fin l.length => sicTensor (w r) (l.get r))).prod := by
  induction l with
  | nil =>
      intro w
      simp [outcomeTransfer]
  | cons A rest ih =>
      intro w
      rw [show outcomeTransfer (A :: rest) w =
            sicTensor (w 0) A * outcomeTransfer rest (fun i => w i.succ) from rfl]
      rw [ih (fun i => w i.succ)]
      simp [List.ofFn_succ, List.prod_cons]

/-- Physical-pair word transported from `Fin N` to the length of `List.ofFn A`. -/
def castPairWord (A : Fin N → SiteTensor I) (s t : Fin N → Bool) :
    Fin (List.ofFn A).length → Bool × Bool :=
  fun r =>
    (s (Fin.cast (List.length_ofFn (f := A)) r),
     t (Fin.cast (List.length_ofFn (f := A)) r))

/-- Measured word transported from `Fin N` to the length of `List.ofFn A`. -/
def castWord (A : Fin N → SiteTensor I) (w : Fin N → Fin 4) :
    Fin (List.ofFn A).length → Fin 4 :=
  fun r => w (Fin.cast (List.length_ofFn (f := A)) r)

/-- A fixed-length physical word uses the actual density transfer. -/
theorem indexedDensityTransfer (A : Fin N → SiteTensor I) (s t : Fin N → Bool) :
    densityTransfer (List.ofFn A) (castPairWord A s t) =
      (List.ofFn (fun r : Fin N => A r (s r) (t r))).prod := by
  rw [densityTransfer_eq_prod_ofFn]
  rw [← ofFn_cast (List.length_ofFn (f := A)).symm
        (fun r : Fin N => A r (s r) (t r))]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  rw [List.get_ofFn]
  rfl

/-- A fixed-length measurement word uses the actual SIC transfer. -/
theorem indexedOutcomeTransfer (A : Fin N → SiteTensor I) (w : Fin N → Fin 4) :
    outcomeTransfer (List.ofFn A) (castWord A w) =
      (List.ofFn (fun r : Fin N => sicTensor (w r) (A r))).prod := by
  rw [outcomeTransfer_eq_prod_ofFn]
  rw [← ofFn_cast (List.length_ofFn (f := A)).symm
        (fun r : Fin N => sicTensor (w r) (A r))]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  rw [List.get_ofFn]
  rfl

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
