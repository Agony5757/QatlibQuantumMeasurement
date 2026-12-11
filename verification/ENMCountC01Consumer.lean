import QatlibQuantumMeasurement.Papers.BlumeKohout10.DeterminantHedge
import QatlibQuantumMeasurement.Papers.BlumeKohout12.RegionCoverage
import QatlibQuantumMeasurement.Papers.ChrRenner12.PredictionAverage
import QatlibQuantumMeasurement.Papers.Kalev16.StrictRecovery
import QatlibQuantumMeasurement.Papers.Sugiyama13.CountModel
import QatlibQuantumMeasurement.Papers.WangScholz19.HalfspaceCoverage

open QatlibQuantumMeasurement.Papers

#check BlumeKohout10.hedged_maximizer_posDef
#check BlumeKohout12.strict_region_coverage
#check ChrRenner12.failure_average_le
#check Kalev16.strict_measurement_exact_fit
#check Kalev16.feasible_measurements_close
#check WangScholz19.halfspace_coverage
#check Sugiyama13.enm_hs_error_measure_le
#check Sugiyama13.weighted_frequency_eq_trial_sum
#check Sugiyama13.frequencyFit_sub_truth
#check Sugiyama13.sum_trialProxy
#check Sugiyama13.centeredFrequencyScore_subgaussian
#check Sugiyama13.enm_product_hs_error_le

open Sugiyama13 in
example (y : (t : Trial (fun _ : Unit => 1)) → Bool) :
    ∑ m : Bool, outcomeFrequency (M := fun _ : Unit => Bool) (fun _ => 1) y () m = 1 :=
  sum_outcomeFrequency (M := fun _ : Unit => Bool) (fun _ => 1) y () (by decide)
