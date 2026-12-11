module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PathNormalize
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDRisk

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Filter MeasureTheory
open scoped Topology

variable {N M : ℕ} {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

set_option maxHeartbeats 1200000 in
/-- A locally unbiased Hermitian estimate of the normalized physical MPDO
from M independent SIC words has the trace-square Fisher lower bound with
the explicit Kraus insertion derivatives for both probabilities and entries. -/
theorem mpdoNorm_traceCR (C : Fin N → K → Bool → Matrix I I ℂ)
    (hM : M ≠ 0) (hz : 0 < (mpdoRaw C).trace.re)
    (T : (Fin M → (Fin N → Fin 4)) → WordMatrix N) (hT : ∀ w, (T w).IsHermitian)
    (hu : ∀ s t b (j : Fin N × KrausAxis I K),
      (fun u => ∑ w, entryPart b (T w s t) *
        sicIIDAxisProb (fun θ => mpdoNorm (krausChart C θ)) 0 j w u) =ᶠ[𝓝 (0 : ℝ)]
        fun u => entryPart b (mpdoNorm (krausChart C (Function.update 0 j u)) s t)) :
    let ρ := fun θ => mpdoNorm (krausChart C θ)
    let dp := fun w (j : Fin N × KrausAxis I K) => sicNormInsert C j.1 j.2 w
    let D := fun s t b (j : Fin N × KrausAxis I K) =>
      entryPart b (mpdoNormInsert C j.1 j.2 s t)
    (∑ s, ∑ t, ∑ b, fisherContrast (sicBornWeight (mpdoNorm C)) (sicScores ρ 0 dp) (D s t b)) / M ≤
      ∑ w, (sicBornIIDLaw M (mpdoNorm C) (by rw [mpdoNorm_trace_re C hz.ne']; exact one_ne_zero)
        (sicNorm_nonneg C hz)).real {w} *
        (((T w - mpdoNorm C) * (T w - mpdoNorm C)).trace.re) := by
  dsimp only
  let ρ := fun θ => mpdoNorm (krausChart C θ)
  let dp := fun w (j : Fin N × KrausAxis I K) => sicNormInsert C j.1 j.2 w
  let D := fun s t b (j : Fin N × KrausAxis I K) => entryPart b (mpdoNormInsert C j.1 j.2 s t)
  have hρ0 : ρ 0 = mpdoNorm C := congrArg mpdoNorm (krausChart_zero C)
  have htrace : (ρ 0).trace.re ≠ 0 := hρ0 ▸ (by rw [mpdoNorm_trace_re C hz.ne']; exact one_ne_zero)
  have hp0 : ∀ w, 0 ≤ sicBornWeight (ρ 0) w := hρ0 ▸ sicNorm_nonneg C hz
  have hloc (j : Fin N × KrausAxis I K) :
      ∀ᶠ u in 𝓝 (0 : ℝ), 0 < (mpdoRaw (krausChart C (Function.update 0 j u))).trace.re :=
    mpdoTrace_axis_pos C j.1 j.2 hz
  have htr (j : Fin N × KrausAxis I K) :
      ∀ᶠ u in 𝓝 (0 : ℝ), (ρ (Function.update 0 j u)).trace.re ≠ 0 :=
    (hloc j).mono fun u h => by
      change (mpdoNorm (krausChart C (Function.update 0 j u))).trace.re ≠ 0
      rw [mpdoNorm_trace_re _ h.ne']
      exact one_ne_zero
  have hp (j : Fin N × KrausAxis I K) (w : Fin N → Fin 4) :
      ∀ᶠ u in 𝓝 (0 : ℝ), 0 ≤ sicAxisProb ρ 0 j w u :=
    (hloc j).mono fun _ h => sicNorm_nonneg _ h w
  have hd (j : Fin N × KrausAxis I K) (w : Fin N → Fin 4) :
      HasDerivAt (sicAxisProb ρ 0 j w) (dp w j) 0 :=
    sicNorm_axis_hasDerivAt C j.1 j.2 w hz
  have hD (s t : Fin N → Bool) (b : Bool) (j : Fin N × KrausAxis I K) :
      HasDerivAt (fun u => entryPart b (ρ (Function.update 0 j u) s t)) (D s t b j) 0 := by
    have h := mpdoNorm_axis_hasDerivAt C j.1 j.2 s t hz.ne'
    cases b
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have h := sicBornIID_traceCR hM ρ 0 dp T D (mpdoNorm_isHermitian _) hT htrace hp0 htr hp hd hD hu
  simpa only [hρ0] using h

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
