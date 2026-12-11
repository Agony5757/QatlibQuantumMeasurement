import QatlibQuantumMeasurement.Papers.DetectorNoise26.Probability
import QatlibQuantumMeasurement.Papers.FerrieKueng15.Simplex
import QatlibQuantumMeasurement.Papers.LocalMinimax26.Cutoff
import QatlibQuantumMeasurement.Papers.LocalMinimax26.TwoPoint
import QatlibQuantumMeasurement.Papers.LocalSICTomo24.SICStatistics
import QatlibQuantumMeasurement.Papers.LocalSICTomo24.Score
import QatlibQuantumMeasurement.Papers.Medlock20.FrameInverse
import QatlibQuantumMeasurement.Papers.Mu19.TraceRegression
import QatlibQuantumMeasurement.Papers.NgEnglert12.MeanRisk
import QatlibQuantumMeasurement.Papers.NgTrine12.Radius
import QatlibQuantumMeasurement.Papers.Quadeer18.Quadratic
import QatlibQuantumMeasurement.Papers.Shang13.Superlevel
import QatlibQuantumMeasurement.Papers.Sugiyama13.LossyENM

open QatlibQuantumMeasurement.Papers
open MeasureTheory

#check DetectorNoise26.bornWeight_depol_lower_qubit
#check DetectorNoise26.noisyEffect_floor
#check FerrieKueng15.converse_two_fin
#check LocalMinimax26.piecewiseRisk_le_confidenceBound
#check LocalMinimax26.wrong_side_left_implies_dist_gt
#check LocalSICTomo24.chainPMF_apply
#check LocalSICTomo24.hasDerivAt_log_div
#check LocalSICTomo24.sicFisher_quadratic_nonneg
#check LocalSICTomo24.sicBorn_scalarCR
#check Medlock20.dual_frame_reconstruction
#check Mu19.real_trace_born_eq_sum
#check NgEnglert12.posteriorMean_minimizes_posteriorRisk
#check NgTrine12.sum_sq_p_le_half
#check Quadeer18.quadraticTraceBregman_eq_trace_sq
#check Shang13.superlevel_maximizes_joint_mass
#check Sugiyama13.lossEffect_isPOVM
#check Sugiyama13.lossyPauliLaw_singleton
#check Sugiyama13.lossyPauliENM_balanced

open Sugiyama13 in
example (j : Fin 3) :
    (lossyPauliLaw (1 / 2) (by norm_num) (by norm_num)
      0 (by simp) j).real {2} = 1 / 2 := by
  rw [lossyPauliLaw_singleton, lossBorn_loss]
  norm_num
