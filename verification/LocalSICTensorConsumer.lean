import QatlibQuantumMeasurement.Papers.LocalSICTomo24.TensorDerivative

open scoped Kronecker ComplexConjugate

namespace QatlibQuantumMeasurement.Verification

open QatlibQuantumMeasurement.Papers.LocalSICTomo24

abbrev OneBond := Fin 1
abbrev OneKraus := Fin 1

private def constantKraus : OneKraus → Bool → Matrix OneBond OneBond ℂ :=
  fun _ _ _ _ => 1

/-- The imaginary perturbation of the diagonal physical factor cancels
between the two factors, including when both labels select the same coordinate. -/
example :
    mpdoTensorDerivative constantKraus 0 false 0 0 true false false (0, 0) (0, 0) = 0 := by
  simp [mpdoTensorDerivative, krausCoordinate, constantKraus, Matrix.kroneckerMap_apply]

/-- Both factors contribute to the real perturbation of the same coordinate. -/
example :
    mpdoTensorDerivative constantKraus 0 false 0 0 false false false (0, 0) (0, 0) = 2 := by
  norm_num [mpdoTensorDerivative, krausCoordinate, constantKraus, Matrix.kroneckerMap_apply]

/-- The complete outcome trace accepts the differentiated physical tensors
through the ordinary public import. -/
example (before after : List (Matrix (OneBond × OneBond) (OneBond × OneBond) ℂ)) :
    HasDerivAt (fun u : ℝ => (before ++ sicTensor 0
      (mpdoTensor (fun k label => constantKraus k label +
        (u : ℂ) • krausCoordinate 0 false 0 0 false k label)) :: after).prod.trace)
      (before.prod * sicTensor 0
        (mpdoTensorDerivative constantKraus 0 false 0 0 false) * after.prod).trace 0 :=
  sic_weight_hasDerivAt before after constantKraus 0 false 0 0 false 0

end QatlibQuantumMeasurement.Verification
