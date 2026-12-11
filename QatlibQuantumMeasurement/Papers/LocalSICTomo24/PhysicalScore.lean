module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PathNormalize
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDLaw
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SupportScore

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open MeasureTheory

variable {N : ℕ} {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The physical product-SIC score obtained from explicit derivatives at the
base point of the Kraus chart, with a zero extension off its support. -/
noncomputable def mpdoScore (C : Fin N → K → Bool → Matrix I I ℂ)
    (w : Fin N → Fin 4) (j : Fin N × KrausAxis I K) : ℝ :=
  supportScore (sicBornWeight (mpdoNorm C) w) (sicNormInsert C j.1 j.2 w)

/-- On positive support the evaluated physical score equals the actual
log Born-weight derivative at the chart origin. -/
theorem mpdoScore_eq_logDeriv (C : Fin N → K → Bool → Matrix I I ℂ)
    (w : Fin N → Fin 4) (j : Fin N × KrausAxis I K) (hz : 0 < (mpdoRaw C).trace.re)
    (hw : sicBornWeight (mpdoNorm C) w ≠ 0) :
    mpdoScore C w j =
      deriv (fun u => Real.log (sicBornWeight (mpdoNorm (krausChart C (Function.update 0 j u))) w)) 0 := by
  let p := fun (_ : Unit) u => sicBornWeight (mpdoNorm (krausChart C (Function.update 0 j u))) w
  have hd : HasDerivAt (p ()) (sicNormInsert C j.1 j.2 w) 0 :=
    sicNorm_axis_hasDerivAt C j.1 j.2 w hz
  have h0 : p () 0 = sicBornWeight (mpdoNorm C) w := by
    simp [p, krausChart_zero]
  have hp : p () 0 ≠ 0 := h0.trans_ne hw
  have h := supportScore_eq_deriv_log p (fun _ => sicNormInsert C j.1 j.2 w) 0 () hd hp
  rw [h0] at h
  exact h

/-- The score convention assigns zero to a word outside the true support. -/
theorem mpdoScore_eq_zero (C : Fin N → K → Bool → Matrix I I ℂ)
    (w : Fin N → Fin 4) (j : Fin N × KrausAxis I K)
    (hw : sicBornWeight (mpdoNorm C) w = 0) : mpdoScore C w j = 0 := by
  simp [mpdoScore, supportScore, hw]

omit [DecidableEq K] in
/-- The joint law of actual independent product-SIC measurements of the
normalized physical MPDO at the chart origin. -/
noncomputable def mpdoShotLaw (M : ℕ) (C : Fin N → K → Bool → Matrix I I ℂ)
    (hz : 0 < (mpdoRaw C).trace.re) : Measure (Fin M → (Fin N → Fin 4)) :=
  sicBornIIDLaw M (mpdoNorm C)
    (by rw [mpdoNorm_trace_re C hz.ne']; exact one_ne_zero) (sicNorm_nonneg C hz)

omit [DecidableEq K] in
/-- The M-shot physical law is a probability measure. -/
instance mpdoShotLaw_prob (M : ℕ) (C : Fin N → K → Bool → Matrix I I ℂ)
    (hz : 0 < (mpdoRaw C).trace.re) : IsProbabilityMeasure (mpdoShotLaw M C hz) := by
  unfold mpdoShotLaw sicBornIIDLaw
  infer_instance

omit [DecidableEq K] in
/-- The physical tuple mass is the product of the normalized word masses. -/
theorem mpdoShotLaw_singleton (M : ℕ) (C : Fin N → K → Bool → Matrix I I ℂ)
    (hz : 0 < (mpdoRaw C).trace.re) (x : Fin M → (Fin N → Fin 4)) :
    (mpdoShotLaw M C hz).real {x} = iidMass (sicBornWeight (mpdoNorm C)) x :=
  sicBornIIDLaw_singleton _ _ _ _ _

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
