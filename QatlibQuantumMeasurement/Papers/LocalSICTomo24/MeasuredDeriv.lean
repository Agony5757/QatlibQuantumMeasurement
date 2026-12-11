module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.MPDOAxes

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

variable {I K : Type*} [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The physical SIC transfer derivative is the local SIC contraction of the
two-term Kraus coordinate derivative. -/
theorem sicTensor_hasDerivAt (C : K → Bool → Matrix I I ℂ) (a : KrausAxis I K)
    (m : Fin 4) (x y : I × I) :
    HasDerivAt
      (fun u : ℝ => sicTensor m
        (mpdoTensor (fun k s => C k s + (u : ℂ) • krausDirection a k s)) x y)
      (sicTensor m (mpdoTensorDerivative C a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) x y) 0 := by
  simp only [sicTensor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro s _
  apply HasDerivAt.fun_sum
  intro t _
  exact (mpdo_tensor_hasDerivAt C a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 s t x y).const_mul
    (sicWeight m s t)

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
