import QatlibQuantumMeasurement.Papers.AchariaGuta17.Hellinger
import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDRisk
import QatlibQuantumMeasurement.Papers.Nunn09.DesignFisher
import QatlibQuantumMeasurement.Papers.VargasFSM24.PairedBorn
import QatlibQuantumMeasurement.Papers.Zambrano26.ConditionalMean

open QatlibQuantumMeasurement.Papers
open LocalSICTomo24 ProbabilityTheory

#check AchariaGuta17.hellingerSq_le_two_abs_sub
#check Nunn09.weightedScoreGram_eq_fisherEntry
#check VargasFSM24.probability_difference
#check Zambrano26.conditional_algebra
#check sicBornIIDLaw_singleton
#check chainIIDLaw_singleton
#check sicBornIID_traceCR

example (p : PMF Bool) :
    iIndepFun (fun i (w : Fin 2 → Bool) => w i) (iidLaw 2 p) :=
  iidLaw_independent 2 p

example :
    let p : Bool → ℝ := fun _ => 1 / 2
    let s : Bool → Unit → ℝ := fun b _ => if b then 1 else -1
    fisherEntry (iidMass (n := 2) p) (iidScore s) () () = 2 := by
  intro p s
  rw [fisherEntry_iid p (by norm_num [p, Fintype.sum_bool]) s
      (fun j => by norm_num [p, s, Fintype.sum_bool])]
  norm_num [p, s, fisherEntry, Fintype.sum_bool]

open scoped Topology

example {N : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : (J → ℝ) → WordMatrix N) (θ : J → ℝ)
    (dp : (Fin N → Fin 4) → J → ℝ) (T : (Fin 2 → (Fin N → Fin 4)) → WordMatrix N)
    (D : (Fin N → Bool) → (Fin N → Bool) → Bool → J → ℝ)
    (hρ : (ρ θ).IsHermitian) (hT : ∀ w, (T w).IsHermitian)
    (hbase : (ρ θ).trace.re ≠ 0) (hp0 : ∀ w, 0 ≤ sicBornWeight (ρ θ) w)
    (htr : ∀ j, ∀ᶠ t in 𝓝 (θ j), (ρ (Function.update θ j t)).trace.re ≠ 0)
    (hp : ∀ j w, ∀ᶠ t in 𝓝 (θ j), 0 ≤ sicAxisProb ρ θ j w t)
    (hd : ∀ j w, HasDerivAt (sicAxisProb ρ θ j w) (dp w j) (θ j))
    (hD : ∀ a b k j, HasDerivAt
      (fun t => entryPart k (ρ (Function.update θ j t) a b)) (D a b k j) (θ j))
    (hu : ∀ a b k j, (fun t => ∑ w, entryPart k (T w a b) * sicIIDAxisProb ρ θ j w t)
      =ᶠ[𝓝 (θ j)] fun t => entryPart k (ρ (Function.update θ j t) a b)) :
    (∑ a, ∑ b, ∑ k, fisherContrast (sicBornWeight (ρ θ)) (sicScores ρ θ dp) (D a b k)) / 2 ≤
      ∑ w, (sicBornIIDLaw 2 (ρ θ) hbase hp0).real {w} *
        (((T w - ρ θ) * (T w - ρ θ)).trace.re) :=
  sicBornIID_traceCR (by decide : (2 : ℕ) ≠ 0) ρ θ dp T D hρ hT hbase hp0 htr hp hd hD hu
