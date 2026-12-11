module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.Medlock20

variable {ι V : Type*}
variable [Fintype ι]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The analysis operator `A_f` of a finite family `f : ι → V`, in the
physics convention of the source: `(A_f v) k = ⟪f k, v⟫`. -/
noncomputable def analysis (f : ι → V) (v : V) : ι → ℝ :=
  fun k => inner ℝ (f k) v

/-- The synthesis operator `F_f` of a finite family `f : ι → V`:
`F_f c = ∑ k, c k • f k`. -/
noncomputable def synthesis (f : ι → V) (c : ι → ℝ) : V :=
  ∑ k, c k • f k

omit [Fintype ι] in
/-- If a map `L` is a left inverse of the analysis operator `A_f`, then `A_f`
is injective.  The left inverse is assumed, not constructed: existence of
such an `L` is exactly the rank hypothesis that `A_f` have full rank. -/
theorem analysis_injective_of_leftInverse {f : ι → V} {L : (ι → ℝ) → V}
    (hL : ∀ v, L (analysis f v) = v) :
    Function.Injective (analysis f) := by
  intro v w hvw
  calc
    v = L (analysis f v) := (hL v).symm
    _ = L (analysis f w) := by rw [hvw]
    _ = w := hL w

/-- Frame form of injectivity: if `g` is dual to `f` in the sense of
Eq. (2.7), then the analysis operator of `f` is injective. -/
theorem analysis_injective_of_dual {f g : ι → V}
    (h : ∀ v, synthesis g (analysis f v) = v) :
    Function.Injective (analysis f) :=
  analysis_injective_of_leftInverse (L := synthesis g) h

/-- Coordinate form of the adjoint identity for the synthesis operator:
`⟪F_f c, v⟫ = ∑ k, c k * ⟪f k, v⟫`.  For real scalars the right-hand side is
the pairing of `c` with the analysis output `A_f v`. -/
theorem inner_synthesis_eq_sum (f : ι → V) (c : ι → ℝ) (v : V) :
    inner ℝ (synthesis f c) v = ∑ k, c k * inner ℝ (f k) v := by
  simp [synthesis, sum_inner, real_inner_smul_left]

/-- The same adjoint identity written directly against the analysis operator. -/
theorem inner_synthesis_eq_analysis_pairing (f : ι → V) (c : ι → ℝ) (v : V) :
    inner ℝ (synthesis f c) v = ∑ k, c k * analysis f v k := by
  rw [inner_synthesis_eq_sum]
  rfl

section HilbertDuality

variable {W : Type*}
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [CompleteSpace V] [CompleteSpace W]

/-- Abstract adjoint form of the symmetry stated after Eq. (2.7).  If `F_g` is
a left inverse of `A_f`, and `F_f`, `F_g` are the Hilbert adjoints of `A_f`,
`A_g`, then `F_f` is a left inverse of `A_g`. -/
theorem dual_frame_symmetry
    (Af Ag : V →L[ℝ] W) (Ff Fg : W →L[ℝ] V)
    (hFf : Ff = ContinuousLinearMap.adjoint Af)
    (hFg : Fg = ContinuousLinearMap.adjoint Ag)
    (h : Fg.comp Af = ContinuousLinearMap.id ℝ V) :
    Ff.comp Ag = ContinuousLinearMap.id ℝ V := by
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at h'
  have hFf' : ContinuousLinearMap.adjoint Af = Ff := hFf.symm
  have hFg' : ContinuousLinearMap.adjoint Fg = Ag := by
    rw [hFg, ContinuousLinearMap.adjoint_adjoint]
  rw [hFf', hFg'] at h'
  exact h'

/-- Pointwise form of `dual_frame_symmetry`, matching Eq. (2.7) directly:
if `F_g (A_f v) = v` for all `v`, then `F_f (A_g v) = v` for all `v`. -/
theorem dual_frame_reconstruction
    (Af Ag : V →L[ℝ] W) (Ff Fg : W →L[ℝ] V)
    (hFf : Ff = ContinuousLinearMap.adjoint Af)
    (hFg : Fg = ContinuousLinearMap.adjoint Ag)
    (h : ∀ v, Fg (Af v) = v) :
    ∀ v, Ff (Ag v) = v := by
  have hcomp : Fg.comp Af = ContinuousLinearMap.id ℝ V := by
    ext v
    simpa [ContinuousLinearMap.comp_apply] using h v
  have hsym := dual_frame_symmetry Af Ag Ff Fg hFf hFg hcomp
  intro v
  have := congrArg (fun T : V →L[ℝ] V => T v) hsym
  simpa [ContinuousLinearMap.comp_apply] using this

end HilbertDuality

end QatlibQuantumMeasurement.Papers.Medlock20
