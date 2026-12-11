import QatlibQuantumMeasurement.Papers.HanGuoWang22.Histogram
import QatlibQuantumMeasurement.Papers.LocalSICTomo24.MPDORisk
import QatlibQuantumMeasurement.Papers.QinJameson23.CountNoise
import QatlibQuantumMeasurement.Papers.Saini25.Tangent

open QatlibQuantumMeasurement.Papers
open LocalSICTomo24 Filter MeasureTheory
open scoped Topology

#check HanGuoWang22.normHist_isProbability
#check QinJameson23.mpo_variance_budget
#check Saini25.trace_affine_path
#check sicBornWeight_eq_chain
#check mpdoNorm_axis_hasDerivAt

example (C : Fin 2 → Unit → Bool → Matrix Unit Unit ℂ)
    (hz : 0 < (mpdoRaw C).trace.re) (w : Fin 2 → Fin 4) :
    HasDerivAt
      (fun u => sicBornWeight
        (mpdoNorm (krausChart C (Function.update 0 (1, (), true, (), (), false) u))) w)
      (sicNormInsert C 1 ((), true, (), (), false) w) 0 :=
  sicNorm_axis_hasDerivAt C 1 ((), true, (), (), false) w hz

example (C : Fin 2 → Unit → Bool → Matrix Unit Unit ℂ)
    (hz : 0 < (mpdoRaw C).trace.re)
    (T : (Fin 2 → (Fin 2 → Fin 4)) → WordMatrix 2) (hT : ∀ w, (T w).IsHermitian)
    (hu : ∀ s t b (j : Fin 2 × KrausAxis Unit Unit),
      (fun u => ∑ w, entryPart b (T w s t) *
        sicIIDAxisProb (fun θ => mpdoNorm (krausChart C θ)) 0 j w u) =ᶠ[𝓝 (0 : ℝ)]
        fun u => entryPart b (mpdoNorm (krausChart C (Function.update 0 j u)) s t)) :
    let ρ := fun θ => mpdoNorm (krausChart C θ)
    let dp := fun w (j : Fin 2 × KrausAxis Unit Unit) => sicNormInsert C j.1 j.2 w
    let D := fun s t b (j : Fin 2 × KrausAxis Unit Unit) =>
      entryPart b (mpdoNormInsert C j.1 j.2 s t)
    (∑ s, ∑ t, ∑ b, fisherContrast (sicBornWeight (mpdoNorm C)) (sicScores ρ 0 dp) (D s t b)) / 2 ≤
      ∑ w, (sicBornIIDLaw 2 (mpdoNorm C) (by rw [mpdoNorm_trace_re C hz.ne']; exact one_ne_zero)
        (sicNorm_nonneg C hz)).real {w} *
        (((T w - mpdoNorm C) * (T w - mpdoNorm C)).trace.re) :=
  mpdoNorm_traceCR C (by decide : (2 : ℕ) ≠ 0) hz T hT hu
