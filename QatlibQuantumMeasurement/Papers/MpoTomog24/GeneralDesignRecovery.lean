module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.SphericalSampleTail
public import QatlibQuantumMeasurement.Papers.MpoTomog24.RecoveryScaling

/-! Lift the pointwise spherical-design tail to low-bond empirical recovery. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

open scoped Matrix.Norms.Frobenius ComplexOrder

/-- The spherical effects all have the same trace when the projectors have unit trace. -/
theorem sphericalEffect_trace_re {I J : Type*} [Fintype I] [Fintype J]
    (P : J → Matrix I I ℂ) (htr : ∀ k, (P k).trace = 1) (k : J) :
    (sphericalEffect P k).trace.re = (Fintype.card I : ℝ) / (Fintype.card J : ℝ) := by
  simp [sphericalEffect, Matrix.trace_smul, Complex.real_smul, htr]

/-- A fixed matrix in the Frobenius unit ball obeys the spherical-design
score tail whenever its normalized Hermitian traceless direction obeys the
coherence cap. -/
theorem raw_matrix_spherical_tail {I J : Type*}
    [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J] [Nonempty J] [DecidableEq J]
    {m t M : ℕ} (ht : m+6 ≤ t) (hd : 2 ≤ Fintype.card I) (hM : 0 < M)
    (P : J → Matrix I I ℂ) (hP : ∀ k, (P k).PosSemidef)
    (hPtr : ∀ k, (P k).trace = 1) (hDesign : UniformTensorMoments t P)
    (X R : Matrix I I ℂ) (hX : ‖X‖ ≤ 1) (hR : R.PosSemidef) (hRtr : R.trace = 1)
    {δ β : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1/2160) (hβ : 0 ≤ β)
    (hOrder : 2*((3*δ/2)*β) ≤ (m : ℝ)*Real.log (1/(4*(3*δ/2))))
    (hBound : ∀ k, |(Fintype.card I : ℝ) * born (P k) (unitCentered X)| ≤ β) :
    let A := sphericalEffect P
    let p := fun k => born (A k) R
    (∑ x : Fin M → J, if δ/(Fintype.card J : ℝ) < bornScore A (empiricalResidual p x) X
      then ∏ j, p (x j) else 0) ≤ Real.exp (-(M : ℝ) * δ^2/12) := by
  dsimp only
  let K := (Fintype.card J : ℝ)
  let A := sphericalEffect P
  let p := fun k => born (A k) R
  let Z := centeredHermitian X
  let Y := unitCentered X
  let u := fun k => (Fintype.card I : ℝ) * born (P k) Y
  have hK : 0 < K := by
    change (0 : ℝ) < Fintype.card J
    exact_mod_cast (Fintype.card_pos (α := J))
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  have hτ := div_pos hδ hK
  have hA (k : J) : (A k).IsHermitian := (hP k).1.smul (by rfl)
  obtain ⟨hp, hp₁⟩ := spherical_born_law (by omega) P hP hDesign R hR hRtr
  have hScale (x : Fin M → J) :
      bornScore A (empiricalResidual p x) X =
        ‖Z‖ * weightedResidual p (fun k => born (A k) Y) x := by
    rw [bornScore_eq_scaled_unit A _ X hA (empiricalResidual_sum_zero p hp₁ hM x) _
      (sphericalEffect_trace_re P hPtr), bornScore_residual_eq]
  by_cases hz : Z = 0
  · have hzero (x : Fin M → J) : bornScore A (empiricalResidual p x) X = 0 := by
      simp only [hScale, hz, norm_zero, zero_mul]
    change (∑ x : Fin M → J,
      if δ/K < bornScore A (empiricalResidual p x) X then ∏ j, p (x j) else 0) ≤ _
    simp [hzero, hτ.not_gt, Real.exp_nonneg]
  have hNorm : ‖Y‖ = 1 := unitCentered_norm X hz
  have hHerm : Y.IsHermitian := (centeredHermitian_isHermitian X).smul (by rfl)
  have hTrace : Y.trace = 0 := by simp [Y, unitCentered, Matrix.trace_smul, centeredHermitian_trace]
  have hZn : ‖Z‖ ≤ 1 := (centeredHermitian_norm_le X).trans hX
  have hPoint (x : Fin M → J) :
      weightedResidual p (fun k => born (A k) Y) x =
        (((∑ j, u (x j)) / M) - ∑ k, p k * u k) / K := by
    have hu (k : J) : born (A k) Y = u k / K := by
      dsimp [A, K, u]
      rw [born_sphericalEffect]
      ring
    simp only [weightedResidual, hu, empiricalResidual, div_mul_eq_mul_div, ← Finset.sum_div,
      mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, weighted_counts_eq_scores]
    simp_rw [mul_comm (u _) (p _)]
    ring
  have hTail := spherical_born_sample_tail (M := M) ht hd P hP hDesign Y R hHerm hTrace hNorm hR hRtr
    hδ hδmax hβ hOrder hBound
  dsimp only at hTail
  change (∑ x : Fin M → J,
    if δ/K < bornScore A (empiricalResidual p x) X then ∏ j, p (x j) else 0) ≤ _
  refine le_trans ?_ hTail
  apply Finset.sum_le_sum
  intro x _
  have hm : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ => hp (x j)
  split_ifs with hx hy
  · exact le_rfl
  · have hr : weightedResidual p (fun k => born (A k) Y) x ≤ δ/K := by
      rw [hPoint, div_le_div_iff_of_pos_right hK, sub_le_iff_le_add, div_le_iff₀ hM₀,
        mul_comm (δ + ∑ k, p k * u k)]
      exact le_of_not_gt hy
    have hh := (mul_le_mul_of_nonneg_left hr (norm_nonneg Z)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hZn hτ.le)
    exact (hx.not_ge (by rwa [hScale])).elim
  · exact hm
  · exact le_rfl


/-- The general-design categorical score tail applies to the actual
constrained MPO estimate, using its normalized differences on the factor net. -/
theorem mpo_spherical_recovery_at_threshold {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {n d R m t M : ℕ} (hd : 0 < d) (hDim : 2 ≤ Fintype.card (Fin (n+1) → Fin d))
    (ht : m+6 ≤ t) (hM : 0 < M) (r : Fin (n+2) → ℕ) (hR : ∀ i, r i ≤ R)
    (P : J → Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hP : ∀ k, (P k).PosSemidef) (hPtr : ∀ k, (P k).trace = 1)
    (hDesign : UniformTensorMoments t P)
    (truth : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hTruth : truth ∈ mpoFeasible (n+1) d r) (hPSD : truth.PosSemidef)
    (estimate : (Fin M → J) → Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hAdm : ∀ x, estimate x ∈ mpoFeasible (n+1) d r)
    (hFit : ∀ x, IsMinOn (fitLoss (sphericalEffect P)
      (fun k => empiricalResidual (fun j => born (sphericalEffect P j) truth) x k +
        born (sphericalEffect P k) truth))
      (mpoFeasible (n+1) d r) (estimate x))
    {δ β : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1/2160) (hβ : 0 ≤ β)
    (hOrder : 2*((3*δ/2)*β) ≤ (m : ℝ) * Real.log (1/(4*(3*δ/2))))
    (hCoherence : ∀ Y : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ,
      Y.IsHermitian → Y.trace = 0 → ‖Y‖ = 1 → HasMpoBondProfile (fun i => 4*r i+1) Y →
      ∀ k, |(Fintype.card (Fin (n+1) → Fin d) : ℝ) * born (P k) Y| ≤ β) :
    (∑ x : Fin M → J, if 6*δ < ‖estimate x - truth‖
      then ∏ j, born (sphericalEffect P (x j)) truth else 0) ≤
      Real.exp (mpoEntropy (n+1) d (2*R) - (M : ℝ) * δ^2/12) := by
  classical
  let I := Fin (n+1) → Fin d
  let : Nonempty I := ⟨fun _ => ⟨0,hd⟩⟩
  let D := (Fintype.card I : ℝ)
  let K := (Fintype.card J : ℝ)
  let A := sphericalEffect P
  let p := fun k => born (A k) truth
  let s := sumUnitProfile r r
  have hK : 0 < K := by
    change (0 : ℝ) < Fintype.card J
    exact_mod_cast (Fintype.card_pos (α := J))
  have hD : 2 ≤ D := by
    change (2 : ℝ) ≤ Fintype.card I
    exact_mod_cast hDim
  have hDp : 0 < D := by linarith
  have hRpos : 0 < R := by have h := hR 0; rw [hTruth.1] at h; omega
  have hs (i : Fin (n+2)) : s i ≤ 2*R := by
    rw [two_mul]
    exact sumUnitProfile_le r r (by omega) hR hR i
  have hsPoint (i : Fin (n+2)) : s i ≤ 2*r i := by
    dsimp [s]
    by_cases hz : i = 0
    · rw [hz, sumUnitProfile_zero, hTruth.1]
      decide
    by_cases hl : i = Fin.last (n+1)
    · rw [hl, sumUnitProfile_last, hTruth.2.1]
      decide
    rw [sumUnitProfile_internal _ _ i hz hl, two_mul]
  have hTruthTr : truth.trace = 1 := hTruth.2.2.2.1
  obtain ⟨hp, _⟩ := spherical_born_law (by omega) P hP hDesign truth hPSD hTruthTr
  obtain ⟨U, hU⟩ := hTruth.2.2.2.2
  have hRep (x : Fin M → J) :
      ∃ T : MpoFactors (n+1) d s, estimate x - truth = ‖estimate x - truth‖ • mpoMatrix T ∧
        ∀ i, mpoFactorNorm i (T i) ≤ 1 := by
    obtain ⟨V, hV⟩ := (hAdm x).2.2.2.2
    simpa only [hU, hV] using exists_mpo_canonical_difference V U
  choose select hSelected hselect using hRep
  obtain ⟨ε, C, hε, hhalf, hCunit, hcover, hcard⟩ :=
    exists_mpo_half_cover (d := d) (show 0 < n+1 by omega) s hs
  let W := (i : Fin (n+1)) → ↥(C i)
  let net (w : W) : MpoFactors (n+1) d s := fun i => (w i).1
  have hnet (w : W) (i : Fin (n+1)) : mpoFactorNorm i (net w i) ≤ 1 :=
    hCunit i (w i).1 (w i).2
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  have hunit (T : MpoFactors (n+1) d s) (hT : ∀ i, mpoFactorNorm i (T i) ≤ 1) :
      ‖mpoMatrix T‖ ≤ 1 := mpoMatrix_norm_le_one (by omega) T
        (sumUnitProfile_zero r r) (sumUnitProfile_last r r) hT
  have hPoint (T : MpoFactors (n+1) d s) (k : J) :
      |D * born (P k) (unitCentered (mpoMatrix T))| ≤ β := by
    by_cases hZ : centeredHermitian (mpoMatrix T) = 0
    · simpa [unitCentered, hZ, born] using hβ
    · let Y := unitCentered (mpoMatrix T)
      have hHerm : Y.IsHermitian := (centeredHermitian_isHermitian _).smul (by rfl)
      have hTrace : Y.trace = 0 := by simp [Y, unitCentered, Matrix.trace_smul, centeredHermitian_trace]
      have hNorm : ‖Y‖ = 1 := unitCentered_norm _ hZ
      have hCap : HasMpoBondProfile (fun i => 4*r i+1) Y :=
        (unitCentered_has_mpoBondProfile T).mono (fun i => by have := hsPoint i; omega)
      exact hCoherence Y hHerm hTrace hNorm hCap k
  have hA (k : J) : (A k).IsHermitian := (hP k).1.smul (by rfl)
  have h2 : UniformSecondMoment A := sphericalEffect_uniformSecondMoment (by omega) P hDesign
  have hTail := mpo_uniform_score_tail_of_pointwise A p hp
    (fun i t => mpoFactorNorm i t ≤ 1) net select hε₀ hhalf hselect hnet hcover hunit
    (fun w => raw_matrix_spherical_tail ht hDim hM P hP hPtr hDesign (mpoMatrix (net w)) truth
      (hunit _ (hnet w)) hPSD hTruthTr hδ hδmax hβ hOrder (hPoint (net w)))
  have hFitTail := mpo_recovery_tail_from_score hd r s A hA h2 truth hTruth p rfl hp
    estimate hAdm hFit select hSelected (div_pos hδ hK) hTail
  have hRadius : 4*(δ/K) / designScale I J ≤ 6*δ := by
    change 4*(δ/K) / (D/(K*(D+1))) ≤ 6*δ
    rw [show 4*(δ/K) / (D/(K*(D+1))) = (4*δ*(D+1))/D by field_simp]
    apply (div_le_iff₀ hDp).2
    nlinarith only [mul_nonneg hδ.le (show 0 ≤ D-2 by linarith)]
  have hSize : (Fintype.card W : ℝ) ≤ Real.exp (mpoEntropy (n+1) d (2*R)) := by
    rw [mpoEntropy, Real.exp_nat_mul, Real.exp_log (by positivity)]
    simp only [W, Fintype.card_pi, Nat.cast_prod, Fintype.card_coe]
    exact hcard
  have hMass := (mul_le_mul_of_nonneg_right hSize
    (Real.exp_nonneg (-(M : ℝ) * δ^2/12)))
  rw [← Real.exp_add] at hMass
  refine le_trans ?_ (hFitTail.trans (by simpa only [sub_eq_add_neg, neg_mul, neg_div] using hMass))
  apply Finset.sum_le_sum
  intro x _
  have hPos : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ => hp (x j)
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (hRadius.trans_lt hx)).elim
  · exact hPos
  · exact le_rfl


/-- The unnormalized scale (n d^2 R^2 log n) in the recovery rate. -/
@[expose] noncomputable def sphericalRecoveryScale (n d R : ℕ) : ℝ :=
  (n : ℝ) * (d : ℝ)^2 * (R : ℝ)^2 * Real.log n

/-- Theorem 2 for at least two sites and a nontrivial measurement dimension.
An explicit sample threshold and the design order give the stated
Frobenius scaling and exponential failure probability. -/
theorem mpo_general_design_sample_rate {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {n d R t M : ℕ} (hn : 2 ≤ n+1) (hd : 0 < d)
    (hDim : 2 ≤ Fintype.card (Fin (n+1) → Fin d)) (ht : 6 ≤ t) (hM : 0 < M)
    (r : Fin (n+2) → ℕ) (hR : ∀ i, r i ≤ R)
    (P : J → Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hP : ∀ k, (P k).PosSemidef) (hPtr : ∀ k, (P k).trace = 1)
    (hDesign : UniformTensorMoments t P)
    (truth : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hTruth : truth ∈ mpoFeasible (n+1) d r) (hPSD : truth.PosSemidef)
    (estimate : (Fin M → J) → Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)
    (hAdm : ∀ x, estimate x ∈ mpoFeasible (n+1) d r)
    (hFit : ∀ x, IsMinOn (fitLoss (sphericalEffect P)
      (fun k => empiricalResidual (fun j => born (sphericalEffect P j) truth) x k +
        born (sphericalEffect P k) truth))
      (mpoFeasible (n+1) d r) (estimate x))
    {β : ℝ} (hβ : 0 ≤ β)
    (hCount : (2160 : ℝ)^2 * (768 * sphericalRecoveryScale (n+1) d R) ≤ M)
    (hOrder : let δ := Real.sqrt (768 * sphericalRecoveryScale (n+1) d R / M)
      2*((3*δ/2)*β) ≤ ((t-6 : ℕ) : ℝ) * Real.log (1/(4*(3*δ/2))))
    (hCoherence : ∀ Y : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ,
      Y.IsHermitian → Y.trace = 0 → ‖Y‖ = 1 → HasMpoBondProfile (fun i => 4*r i+1) Y →
      ∀ k, |(Fintype.card (Fin (n+1) → Fin d) : ℝ) * born (P k) Y| ≤ β) :
    (∑ x : Fin M → J, if 6 * Real.sqrt (768 * sphericalRecoveryScale (n+1) d R / M) <
        ‖estimate x - truth‖ then ∏ j, born (sphericalEffect P (x j)) truth else 0) ≤
      Real.exp (-(32 * sphericalRecoveryScale (n+1) d R)) := by
  let L := sphericalRecoveryScale (n+1) d R
  let δ := Real.sqrt (768 * L / M)
  have hRpos : 0 < R := by have h := hR 0; rw [hTruth.1] at h; omega
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  have hN : (1 : ℝ) < ((n+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n+1)
  have hL : 0 < L := by
    dsimp [L, sphericalRecoveryScale]
    have hlog := Real.log_pos hN
    positivity
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδsq : δ^2 = 768 * L / M := Real.sq_sqrt (by positivity)
  have hδMax : δ ≤ 1/2160 := by
    apply (sq_le_sq₀ hδ.le (by norm_num)).mp
    rw [hδsq, div_le_iff₀ hM₀]
    change (2160 : ℝ)^2 * (768 * L) ≤ M at hCount
    norm_num at hCount ⊢
    linarith only [hCount]
  have hBound := mpo_spherical_recovery_at_threshold (m := t-6) hd hDim (by omega) hM r hR P hP hPtr hDesign
    truth hTruth hPSD estimate hAdm hFit hδ hδMax hβ hOrder hCoherence
  refine hBound.trans (Real.exp_le_exp.mpr ?_)
  have hLhi : mpoEntropy (n+1) d (2*R) ≤ 32*L := by
    dsimp [L, sphericalRecoveryScale]
    have h := (entropy_between (d := d) (R := R) hn).2
    linarith only [h]
  rw [hδsq]
  have hCancel : (M : ℝ) * (768 * L / M) / 12 = 64 * L := by
    field_simp
    ring
  rw [hCancel]
  linarith only [hLhi]

end QatlibQuantumMeasurement.Papers.MpoTomog24
