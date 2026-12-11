module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open scoped Kronecker ComplexConjugate
open Matrix

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A] [DecidableEq I] [DecidableEq J]

/-- Two local tensor families with a common physical label. -/
abbrev PairedSite (A I J : Type*) := (A → Matrix I I ℂ) × (A → Matrix J J ℂ)

/-- The two ordered tensor products corresponding to the same physical word. -/
def pairedWord (L : Matrix I I ℂ) (R : Matrix J J ℂ) :
    (sites : List (PairedSite A I J)) → (Fin sites.length → A) → Matrix I I ℂ × Matrix J J ℂ
  | [], _ => (L, R)
  | S :: sites, w => pairedWord (L * S.1 (w 0)) (R * S.2 (w 0)) sites (fun i => w i.succ)

/-- The ordered transfer product contracts the physical labels locally. -/
def gramTransfer : List (PairedSite A I J) → Matrix (I × J) (I × J) ℂ
  | [] => 1
  | S :: sites => (∑ a : A, S.1 a ⊗ₖ (S.2 a).map conj) * gramTransfer sites

/-- The sum of paired trace products for a common physical word equals the trace
of the double-layer transfer product. This applies to the two Eq. (14) insertion
families in the Jacobian Gram formula Eq. (13). -/
theorem sum_tracePair_eq_transfer (L : Matrix I I ℂ) (R : Matrix J J ℂ)
    (sites : List (PairedSite A I J)) :
    (∑ w : Fin sites.length → A, let p := pairedWord L R sites w; p.1.trace * conj p.2.trace) =
      ((L ⊗ₖ R.map conj) * gramTransfer sites).trace := by
  induction sites generalizing L R with
  | nil =>
      have : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty _
      simp [pairedWord, gramTransfer, trace_kronecker, AddMonoidHom.map_trace]
  | cons S sites ih =>
      let e : (A × (Fin sites.length → A)) ≃ (Fin (sites.length + 1) → A) :=
        Fin.consEquiv (fun _ => A)
      let f := fun aw : A × (Fin sites.length → A) =>
        let p := pairedWord (L * S.1 aw.1) (R * S.2 aw.1) sites aw.2
        p.1.trace * conj p.2.trace
      let g := fun w : Fin (sites.length + 1) → A =>
        let p := pairedWord L R (S :: sites) w
        p.1.trace * conj p.2.trace
      have h := Fintype.sum_equiv e f g (by
        intro aw
        rcases aw with ⟨a, w⟩
        simp [f, g, e, Fin.consEquiv, pairedWord])
      change (∑ w, g w) = _
      rw [← h, Fintype.sum_prod_type]
      change (∑ a : A, ∑ w : Fin sites.length → A,
        let p := pairedWord (L * S.1 a) (R * S.2 a) sites w;
        p.1.trace * conj p.2.trace) = _
      simp_rw [ih, Matrix.map_mul]
      simp only [gramTransfer, ← Matrix.mul_assoc (L ⊗ₖ R.map conj),
        Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_kronecker_mul]

/-- With identity initial matrices the Jacobian Gram contraction uses only
the local transfer matrices; neither initial matrix contributes a factor. -/
theorem gramTrace_eq_transfer (sites : List (PairedSite A I J)) :
    (∑ w : Fin sites.length → A, let p := pairedWord 1 1 sites w; p.1.trace * conj p.2.trace) =
      (gramTransfer sites).trace := by
  simpa [Matrix.map_one, Matrix.one_kronecker_one] using
    (sum_tracePair_eq_transfer (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) sites)

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
