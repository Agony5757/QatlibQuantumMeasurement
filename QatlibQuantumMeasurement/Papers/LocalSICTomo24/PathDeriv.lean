module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.OrderedDeriv
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.MeasuredDeriv

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Matrix

variable {N : ℕ} {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The unnormalized physical MPDO entry as its ordered product of
ket/bra transfer matrices, with the physical word length fixed by the chart. -/
def mpdoRaw (C : Fin N → K → Bool → Matrix I I ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun s t => (List.ofFn fun r => mpdoTensor (C r) (s r) (t r)).prod.trace

/-- The unnormalized measured word weight, by the ordered SIC contractions
of the same physical tensors. -/
noncomputable def sicRaw (C : Fin N → K → Bool → Matrix I I ℂ) (w : Fin N → Fin 4) : ℝ :=
  (List.ofFn fun r => sicTensor (w r) (mpdoTensor (C r))).prod.trace.re

/-- The raw MPDO matrix derivative for one Kraus coordinate, with exactly
one derivative transfer inserted at the selected site. -/
noncomputable def mpdoInsert (C : Fin N → K → Bool → Matrix I I ℂ) (r : Fin N)
    (a : KrausAxis I K) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun s t => (siteReplace (fun j => mpdoTensor (C j) (s j) (t j)) r
    (mpdoTensorDerivative (C r) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (s r) (t r))).trace

/-- The real derivative insertion for the unnormalized measured word. -/
noncomputable def sicInsert (C : Fin N → K → Bool → Matrix I I ℂ) (r : Fin N)
    (a : KrausAxis I K) (w : Fin N → Fin 4) : ℝ :=
  (siteReplace (fun j => sicTensor (w j) (mpdoTensor (C j))) r
    (sicTensor (w r) (mpdoTensorDerivative (C r) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2))).trace.re

/-- A physical coordinate path differentiates the complete raw density at
the actual indexed entry, including the two conjugate Kraus contributions. -/
theorem mpdoRaw_axis_hasDerivAt (C : Fin N → K → Bool → Matrix I I ℂ)
    (r : Fin N) (a : KrausAxis I K) (s t : Fin N → Bool) :
    HasDerivAt (fun u => mpdoRaw (krausChart C (Function.update 0 (r, a) u)) s t)
      (mpdoInsert C r a s t) 0 := by
  simp only [krausChart_update, mpdoRaw, mpdoInsert]
  have heq (u : ℝ) :
      (fun j => mpdoTensor ((Function.update C r
        (fun k l => C r k l + (u : ℂ) • krausDirection a k l)) j) (s j) (t j)) =
      Function.update (fun j => mpdoTensor (C j) (s j) (t j)) r
        (mpdoTensor (fun k l => C r k l + (u : ℂ) • krausDirection a k l) (s r) (t r)) := by
    funext j
    by_cases h : j = r
    · subst j
      simp
    · simp [Function.update_of_ne h]
  simp_rw [heq]
  apply hasDerivAt_trace_siteReplace
  exact mpdo_tensor_hasDerivAt (C r) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 _ _

/-- The measured branch of the same coordinate path differentiates the
actual ordered SIC contraction with the contracted derivative insertion. -/
theorem sicRaw_axis_hasDerivAt (C : Fin N → K → Bool → Matrix I I ℂ)
    (r : Fin N) (a : KrausAxis I K) (w : Fin N → Fin 4) :
    HasDerivAt (fun u => sicRaw (krausChart C (Function.update 0 (r, a) u)) w)
      (sicInsert C r a w) 0 := by
  simp only [krausChart_update, sicRaw, sicInsert]
  have heq (u : ℝ) :
      (fun j => sicTensor (w j) (mpdoTensor ((Function.update C r
        (fun k l => C r k l + (u : ℂ) • krausDirection a k l)) j))) =
      Function.update (fun j => sicTensor (w j) (mpdoTensor (C j))) r
        (sicTensor (w r) (mpdoTensor (fun k l => C r k l + (u : ℂ) • krausDirection a k l))) := by
    funext j
    by_cases h : j = r
    · subst j
      simp
    · simp [Function.update_of_ne h]
  simp_rw [heq]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_trace_siteReplace _ _ _ _ (sicTensor_hasDerivAt (C r) a (w r)))

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
