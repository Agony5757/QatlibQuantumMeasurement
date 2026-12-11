module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.TensorDerivative
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

/-- Entrywise differentiation commutes with the finite matrix trace. -/
theorem trace_hasDerivAt {A : Type*} [Fintype A] (X : ℝ → Matrix A A ℂ)
    (D : Matrix A A ℂ) (t : ℝ) (h : ∀ a b, HasDerivAt (fun u => X u a b) (D a b) t) :
    HasDerivAt (fun u => (X u).trace) D.trace t := by
  simpa only [Matrix.trace, Matrix.diag_apply] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => h a a))

/-- The real trace derivative is the real part of the complex trace derivative
along a real parameter. -/
theorem realTrace_hasDerivAt {A : Type*} [Fintype A] (X : ℝ → Matrix A A ℂ)
    (D : Matrix A A ℂ) (t : ℝ) (h : ∀ a b, HasDerivAt (fun u => X u a b) (D a b) t) :
    HasDerivAt (fun u => (X u).trace.re) D.trace.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (trace_hasDerivAt X D t h)

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
