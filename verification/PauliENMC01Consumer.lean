import QatlibQuantumMeasurement.Papers.Ling08.CountLikelihood
import QatlibQuantumMeasurement.Papers.Sugiyama12.AffineBorn
import QatlibQuantumMeasurement.Papers.Sugiyama13.PauliENM
import QatlibQuantumMeasurement.Papers.Yamagata11.PauliFisher
import QatlibQuantumMeasurement.Papers.Zhu14.CategoricalCov

open QatlibQuantumMeasurement.Papers

#check Ling08.sequence_likelihood_eq_counts
#check Sugiyama12.affineEffect_born
#check Sugiyama13.pauli_ic
#check Sugiyama13.qubit_hs_eq_bloch
#check Sugiyama13.qubit_trace_eq_bloch
#check Sugiyama13.pauliLaw_singleton
#check Sugiyama13.pauli_inverse_left
#check Sugiyama13.pauliENM_operator_hs_bound
#check Sugiyama13.pauliENM_trace_bound
#check Sugiyama13.pauliENM_balanced_trace
#check Yamagata11.pauliFisher_diagonal
#check Zhu14.categorical_covariance_trace

open Sugiyama13 in
example (j : Fin 3) (b : Bool) :
    (qubitMatrix 0 * pauliEffect j b).trace.re = 1 / 2 := by
  rw [pauliBorn]
  simp
