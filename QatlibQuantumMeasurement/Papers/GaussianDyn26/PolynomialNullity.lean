module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.MvPolynomial

public section

set_option autoImplicit false

open MeasureTheory Filter MvPolynomial

namespace QatlibQuantumMeasurement.Papers.GaussianDyn26

private theorem ae_eval_ne_zero_fin (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x : Fin n → ℝ, MvPolynomial.eval x p ≠ 0 := by
  induction n with
  | zero =>
    apply Filter.Eventually.of_forall
    intro x
    have hinj : Function.Injective (MvPolynomial.aeval x : MvPolynomial (Fin 0) ℝ →ₐ[ℝ] ℝ) :=
      (MvPolynomial.aeval_injective_iff_of_isEmpty).mpr (by simpa using (Function.injective_id))
    intro hx
    apply hp
    exact hinj (by simpa only [MvPolynomial.aeval_eq_eval, map_zero] using hx)
  | succ n ih =>
    let q := MvPolynomial.finSuccEquiv ℝ n p
    have hq : q ≠ 0 := fun h => hp ((MvPolynomial.finSuccEquiv ℝ n).injective
      (h.trans (map_zero _).symm))
    have coeffNe : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have htail := ih _ coeffNe
    have hsections : ∀ᵐ s : Fin n → ℝ, ∀ᵐ y : ℝ,
        MvPolynomial.eval (Fin.cons y s) p ≠ 0 := by
      filter_upwards [htail] with s hs
      have hmap : q.map (MvPolynomial.eval s) ≠ 0 := by
        intro hz
        apply hs
        have hzcoeff := congrArg (fun r : Polynomial ℝ => r.coeff q.natDegree) hz
        simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using hzcoeff
      have hz := (Polynomial.finite_setOfPred_isRoot hmap).measure_zero (volume : Measure ℝ)
      apply ae_iff.mpr
      simpa only [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.IsRoot, not_not] using hz
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hcons : Continuous (fun z : ℝ × (Fin n → ℝ) =>
        (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_fst
      · change Continuous (fun z : ℝ × (Fin n → ℝ) => z.2 j)
        exact (continuous_apply j).comp continuous_snd
    have hmeas : MeasurableSet {z : ℝ × (Fin n → ℝ) |
        MvPolynomial.eval (Fin.cons z.1 z.2) p ≠ 0} :=
      (isOpen_ne.preimage ((MvPolynomial.continuous_eval p).comp hcons)).measurableSet
    have hprod : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))),
        MvPolynomial.eval (Fin.cons z.1 z.2) p ≠ 0 := by
      exact (Measure.ae_prod_iff_ae_ae hmeas).2 ((Measure.ae_ae_comm hmeas).2 hsections)
    have hp : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    filter_upwards [hp.quasiMeasurePreserving.ae hprod] with x hx
    have hinv (z : ℝ × (Fin n → ℝ)) : (Fin.cons z.1 z.2 : Fin (n+1) → ℝ) = e.symm z := by
      change _ = @Fin.insertNth n (fun _ => ℝ) 0 z.1 z.2
      rw [Fin.insertNth_zero']
    rwa [hinv, e.symm_apply_apply] at hx

/-- A nonzero real polynomial in finitely many variables is nonzero
almost everywhere for the product of the coordinate Lebesgue measures. -/
theorem ae_eval_ne_zero {J : Type*} [Fintype J] (p : MvPolynomial J ℝ) (hp : p ≠ 0) :
    ∀ᵐ x : J → ℝ, MvPolynomial.eval x p ≠ 0 := by
  let e := Fintype.equivFin J
  have hq : MvPolynomial.rename e p ≠ 0 := by
    intro h
    exact hp ((MvPolynomial.rename_injective e e.injective) (h.trans (map_zero _).symm))
  have h := ae_eval_ne_zero_fin _ _ hq
  let r := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card J) => ℝ) e
  have hm : MeasurePreserving r := volume_measurePreserving_piCongrLeft _ _
  filter_upwards [hm.quasiMeasurePreserving.ae h] with x hx
  have hr : r x ∘ e = x := by
    funext i
    exact MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) x i
  rwa [MvPolynomial.eval_rename, hr] at hx

end QatlibQuantumMeasurement.Papers.GaussianDyn26
