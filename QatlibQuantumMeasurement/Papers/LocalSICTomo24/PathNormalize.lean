module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PathDeriv
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.ChainSemantics
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.PhysicalDensity
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IndexedChain

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Filter Matrix
open scoped Topology

variable {N : ℕ} {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- The trace-normalized physical state in the Kraus parametrization. -/
noncomputable def mpdoNorm (C : Fin N → K → Bool → Matrix I I ℂ) : WordMatrix N :=
  (((mpdoRaw C).trace.re⁻¹ : ℝ) : ℂ) • mpdoRaw C

/-- The real coordinate derivative of an actual normalized word probability,
including the derivative of the total trace. -/
noncomputable def sicNormInsert (C : Fin N → K → Bool → Matrix I I ℂ)
    (r : Fin N) (a : KrausAxis I K) (w : Fin N → Fin 4) : ℝ :=
  let z := (mpdoRaw C).trace.re
  (sicInsert C r a w * z - sicRaw C w * (mpdoInsert C r a).trace.re) / z ^ 2

/-- The complex entry derivative of the trace-normalized physical state. -/
noncomputable def mpdoNormInsert (C : Fin N → K → Bool → Matrix I I ℂ)
    (r : Fin N) (a : KrausAxis I K) (s t : Fin N → Bool) : ℂ :=
  let z : ℂ := ((mpdoRaw C).trace.re : ℂ)
  (mpdoInsert C r a s t * z - mpdoRaw C s t * ((mpdoInsert C r a).trace.re : ℂ)) / z ^ 2

/-- The real normalizer is differentiable along the selected physical
coordinate, with derivative equal to the trace of the inserted density. -/
theorem mpdoTrace_axis_hasDerivAt (C : Fin N → K → Bool → Matrix I I ℂ)
    (r : Fin N) (a : KrausAxis I K) :
    HasDerivAt (fun u => (mpdoRaw (krausChart C (Function.update 0 (r, a) u))).trace.re)
      (mpdoInsert C r a).trace.re 0 :=
  realTrace_hasDerivAt _ _ _ (mpdoRaw_axis_hasDerivAt C r a)

/-- A positive total trace remains positive along each local physical
coordinate path in a neighborhood of its base point. -/
theorem mpdoTrace_axis_pos (C : Fin N → K → Bool → Matrix I I ℂ)
    (r : Fin N) (a : KrausAxis I K) (hz : 0 < (mpdoRaw C).trace.re) :
    ∀ᶠ u in 𝓝 (0 : ℝ), 0 < (mpdoRaw (krausChart C (Function.update 0 (r, a) u))).trace.re := by
  have hbase : 0 < (mpdoRaw (krausChart C (Function.update 0 (r, a) 0))).trace.re := by
    simpa [Function.update_eq_self, krausChart_zero] using hz
  exact (mpdoTrace_axis_hasDerivAt C r a).continuousAt.eventually_const_lt hbase

/-- The end-to-end entry derivative includes the real trace quotient of the
physical MPDO, with no assumption that the perturbed raw trace is constant. -/
theorem mpdoNorm_axis_hasDerivAt (C : Fin N → K → Bool → Matrix I I ℂ)
    (r : Fin N) (a : KrausAxis I K) (s t : Fin N → Bool) (hz : (mpdoRaw C).trace.re ≠ 0) :
    HasDerivAt (fun u => mpdoNorm (krausChart C (Function.update 0 (r, a) u)) s t)
      (mpdoNormInsert C r a s t) 0 := by
  have hZ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (mpdoTrace_axis_hasDerivAt C r a)
  change HasDerivAt (fun u => ((mpdoRaw (krausChart C (Function.update 0 (r, a) u))).trace.re : ℂ))
    ((mpdoInsert C r a).trace.re : ℂ) 0 at hZ
  have hn : ((mpdoRaw (krausChart C (Function.update 0 (r, a) 0))).trace.re : ℂ) ≠ 0 := by
    simpa [Function.update_eq_self, krausChart_zero] using hz
  let Q := fun u => krausChart C (Function.update 0 (r, a) u)
  have hquot : HasDerivAt (fun u => mpdoRaw (Q u) s t / ((mpdoRaw (Q u)).trace.re : ℂ))
      ((mpdoInsert C r a s t * ((mpdoRaw (Q 0)).trace.re : ℂ) -
        mpdoRaw (Q 0) s t * ((mpdoInsert C r a).trace.re : ℂ)) /
          ((mpdoRaw (Q 0)).trace.re : ℂ) ^ 2) 0 :=
    (mpdoRaw_axis_hasDerivAt C r a s t).div hZ hn
  simpa [Q, mpdoNorm, mpdoNormInsert, Function.update_eq_self, krausChart_zero, div_eq_inv_mul] using hquot


omit [DecidableEq K] in
/-- The raw state is the existing physical MPDO with the same list of Kraus
sites, with its dependent word index reindexed to the chart length. -/
theorem mpdoRaw_eq_density (C : Fin N → K → Bool → Matrix I I ℂ) :
    mpdoRaw C = densityAtLength ((List.ofFn C).map mpdoTensor) (by simp) := by
  have identified (S : List (SiteTensor I)) (h : S.length = N)
      (heq : S = List.ofFn (fun j => mpdoTensor (C j))) :
      mpdoRaw C = densityAtLength S h := by
    subst S
    ext s t
    exact congrArg Matrix.trace (indexedDensityTransfer (fun j => mpdoTensor (C j)) s t).symm
  exact identified _ _ List.map_ofFn

omit [DecidableEq K] in
/-- The raw weight is the actual product-SIC Born numerator of the chart. -/
theorem sicRaw_eq_born (C : Fin N → K → Bool → Matrix I I ℂ) (w : Fin N → Fin 4) :
    sicRaw C w = (mpdoRaw C * wordEffect w).trace.re := by
  rw [mpdoRaw_eq_density, bornAtLength_eq_outcome]
  have identified (S : List (SiteTensor I)) (h : S.length = N)
      (heq : S = List.ofFn (fun j => mpdoTensor (C j))) :
      sicRaw C w = (outcomeTransfer S (fun i => w (Fin.cast h i))).trace.re := by
    subst S
    exact congrArg (fun A : Matrix (I × I) (I × I) ℂ => A.trace.re)
      (indexedOutcomeTransfer (fun j => mpdoTensor (C j)) w).symm
  exact identified _ _ List.map_ofFn

omit [DecidableEq K] in
/-- For nonzero real trace, the normalized product-SIC outcome probability
is exactly the weight of the physical conditional chain sampler. -/
theorem sicBornWeight_eq_chain (C : Fin N → K → Bool → Matrix I I ℂ)
    (hz : (mpdoRaw C).trace.re ≠ 0) (w : Fin N → Fin 4) :
    sicBornWeight (mpdoRaw C) w =
      chainWeight (List.ofFn C) (fun i => w (Fin.cast (by simp) i)) := by
  rw [mpdoRaw_eq_density] at hz ⊢
  rw [densityAtLength_trace] at hz
  exact (chainWeight_eq_bornAtLength _ _ hz _).symm

omit [DecidableEq K] in
/-- Normalization by the positive physical trace has unit real trace. -/
theorem mpdoNorm_trace_re (C : Fin N → K → Bool → Matrix I I ℂ)
    (hz : (mpdoRaw C).trace.re ≠ 0) : (mpdoNorm C).trace.re = 1 := by
  rw [mpdoNorm, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ hz]

omit [DecidableEq K] in
/-- The normalized state is Hermitian because it is a real multiple of a
physical MPDO density. -/
theorem mpdoNorm_isHermitian (C : Fin N → K → Bool → Matrix I I ℂ) :
    (mpdoNorm C).IsHermitian := by
  have hRaw : (mpdoRaw C).IsHermitian := by
    rw [mpdoRaw_eq_density]
    exact (mpdo_density_posSemidef (List.ofFn C)).1.submatrix _
  exact hRaw.smul (isSelfAdjoint_iff.mpr (Complex.conj_ofReal _))

omit [DecidableEq K] in
/-- Taking the Born weight of the trace-normalized state agrees with
normalizing the raw word contraction once. -/
theorem sicBornWeight_mpdoNorm (C : Fin N → K → Bool → Matrix I I ℂ)
    (hz : (mpdoRaw C).trace.re ≠ 0) (w : Fin N → Fin 4) :
    sicBornWeight (mpdoNorm C) w = sicRaw C w / (mpdoRaw C).trace.re := by
  rw [sicBornWeight, mpdoNorm_trace_re C hz, div_one, mpdoNorm, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← sicRaw_eq_born, div_eq_inv_mul]

/-- The differentiable probability is the normalized Born probability of
the actual physical chart, with the explicit quotient derivative. -/
theorem sicNorm_axis_hasDerivAt (C : Fin N → K → Bool → Matrix I I ℂ)
    (r : Fin N) (a : KrausAxis I K) (w : Fin N → Fin 4) (hz : 0 < (mpdoRaw C).trace.re) :
    HasDerivAt (fun u => sicBornWeight (mpdoNorm (krausChart C (Function.update 0 (r, a) u))) w)
      (sicNormInsert C r a w) 0 := by
  have h0 : (mpdoRaw (krausChart C (Function.update 0 (r, a) 0))).trace.re ≠ 0 := by
    simpa [Function.update_eq_self, krausChart_zero] using hz.ne'
  let Q := fun u => krausChart C (Function.update 0 (r, a) u)
  have hquot : HasDerivAt (fun u => sicRaw (Q u) w / (mpdoRaw (Q u)).trace.re)
      ((sicInsert C r a w * (mpdoRaw (Q 0)).trace.re -
        sicRaw (Q 0) w * (mpdoInsert C r a).trace.re) / (mpdoRaw (Q 0)).trace.re ^ 2) 0 :=
    (sicRaw_axis_hasDerivAt C r a w).div (mpdoTrace_axis_hasDerivAt C r a) h0
  have heq : (fun u => sicBornWeight (mpdoNorm (krausChart C (Function.update 0 (r, a) u))) w)
      =ᶠ[𝓝 (0 : ℝ)] (fun u => sicRaw (krausChart C (Function.update 0 (r, a) u)) w /
        (mpdoRaw (krausChart C (Function.update 0 (r, a) u))).trace.re) :=
    (mpdoTrace_axis_pos C r a hz).mono fun u hu => sicBornWeight_mpdoNorm _ hu.ne' _
  apply heq.hasDerivAt_iff.mpr
  simpa [Q, sicNormInsert, Function.update_eq_self, krausChart_zero] using hquot

omit [DecidableEq K] in
/-- Under positive total trace, nonnegative probabilities follow from
the physical chain and hold locally along the same path. -/
theorem sicNorm_nonneg (C : Fin N → K → Bool → Matrix I I ℂ)
    (hz : 0 < (mpdoRaw C).trace.re) (w : Fin N → Fin 4) :
    0 ≤ sicBornWeight (mpdoNorm C) w := by
  rw [sicBornWeight_mpdoNorm C hz.ne', sicRaw_eq_born, ← sicBornWeight, sicBornWeight_eq_chain C hz.ne']
  have hpos := hz
  rw [mpdoRaw_eq_density, densityAtLength_trace] at hpos
  exact chainWeight_nonneg _ hpos _

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
