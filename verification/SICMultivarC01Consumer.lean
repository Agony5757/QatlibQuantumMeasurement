import QatlibQuantumMeasurement.Papers.Acharya25.MICTrace
import QatlibQuantumMeasurement.Papers.Fujiwara16.Logit
import QatlibQuantumMeasurement.Papers.Innocenti23.ShadowMean
import QatlibQuantumMeasurement.Papers.LocalSICTomo24.MultivarCR
import QatlibQuantumMeasurement.Papers.YoshidaSIC22.COBTrace

open QatlibQuantumMeasurement.Papers
open LocalSICTomo24

#check Acharya25.trace_mic
#check Fujiwara16.hasDerivAt_logit
#check Innocenti23.sum_prob_mul_inner_dual_eq_inner
#check YoshidaSIC22.sum_interp_eq_one
#check gramPseudoInv_apply_of_mem_range
#check supportScore_moment
#check weightedScores_gram
#check sicBorn_traceCR

example :
    let p : Bool → ℝ := fun _ => 1 / 2
    let e : Bool → ℝ := fun b => if b then 1 else -1
    let score : Bool → Fin 2 → ℝ := fun b j => if j = 0 then e b else 0
    let g : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
    fisherContrast p score g ≤ 1 := by
  intro p e score g
  unfold fisherContrast
  have h := weightedFisher_contrast p score e g (fun b => by norm_num [p])
    (fun j => by fin_cases j <;> norm_num [Fintype.sum_bool, p, e, score, g])
  exact h.trans_eq (by norm_num [Fintype.sum_bool, p, e])
