module

public import QatlibQuantumMeasurement.Papers.MpoTomog24.CanonicalChain
public import QatlibQuantumMeasurement.Papers.MpoTomog24.FactorOperations
public import QatlibQuantumMeasurement.Papers.MpoTomog24.FactorSum
public import QatlibQuantumMeasurement.Papers.MpoTomog24.MatrixScore

/-! The bond caps of normalized differences and normalized centered
directions, as used by the empirical estimate in Appendix C. -/

public section

set_option autoImplicit false

open scoped Matrix.Norms.Frobenius

namespace QatlibQuantumMeasurement.Papers.MpoTomog24

/-- A closed MPO representation bounded separately on each bond. -/
@[expose] def HasMpoBondProfile {n d : ℕ} (cap : Fin (n+1) → ℕ)
    (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) : Prop :=
  ∃ r : Fin (n+1) → ℕ, r 0 = 1 ∧ r (Fin.last n) = 1 ∧ (∀ i, r i ≤ cap i) ∧
    ∃ T : MpoFactors n d r, mpoMatrix T = X

/-- A closed MPO representation at a uniform upper bound on every bond. -/
@[expose] def HasMpoBondCap {n d : ℕ} (R : ℕ)
    (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) : Prop :=
  HasMpoBondProfile (fun _ => R) X

/-- A representation within one cap also lies within a larger pointwise cap. -/
theorem HasMpoBondProfile.mono {n d : ℕ} {cap cap' : Fin (n+1) → ℕ}
    {X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ}
    (h : HasMpoBondProfile cap X) (hcap : ∀ i, cap i ≤ cap' i) :
    HasMpoBondProfile cap' X := by
  obtain ⟨r, h₀, h₁, hr, T, hT⟩ := h
  exact ⟨r, h₀, h₁, fun i => (hr i).trans (hcap i), T, hT⟩

/-- Real scaling preserves the bond profile. -/
theorem exists_mpo_real_scale {n d : ℕ} {r : Fin (n+2) → ℕ}
    (c : ℝ) (T : MpoFactors (n+1) d r) :
    ∃ S : MpoFactors (n+1) d r, mpoMatrix S = c • mpoMatrix T := by
  obtain ⟨S, hS⟩ := exists_mpo_scale (algebraMap ℝ ℂ c) T
  exact ⟨S, hS.trans (algebraMap_smul ℂ c (mpoMatrix T))⟩

/-- Matrix differences have exactly the same constructive profile cap as sums. -/
theorem exists_mpo_sub {n d : ℕ} {r s : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (U : MpoFactors (n+1) d s) :
    ∃ S : MpoFactors (n+1) d (sumUnitProfile r s), mpoMatrix S = mpoMatrix T - mpoMatrix U := by
  obtain ⟨V, hV⟩ := exists_mpo_real_scale (-1) U
  obtain ⟨S, hS⟩ := exists_mpo_sum T V
  exact ⟨S, by rw [hS, hV, neg_one_smul, sub_eq_add_neg]⟩

/-- The normalized difference is represented on the sum profile and its
factors can be made admissible without further increasing any bond. -/
theorem exists_mpo_canonical_difference {n d : ℕ} {r s : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (U : MpoFactors (n+1) d s) :
    ∃ S : MpoFactors (n+1) d (sumUnitProfile r s),
      mpoMatrix T - mpoMatrix U = ‖mpoMatrix T - mpoMatrix U‖ • mpoMatrix S ∧
      ∀ i, mpoFactorNorm i (S i) ≤ 1 := by
  obtain ⟨V, hV⟩ := exists_mpo_sub T U
  let Z := mpoMatrix T - mpoMatrix U
  obtain ⟨W, hW⟩ := exists_mpo_real_scale ‖Z‖⁻¹ V
  have hn : frobeniusUnfold (mpoMatrix W) ≤ 1 := by
    rw [hW, hV, frobeniusUnfold, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg Z))]
    change ‖Z‖⁻¹ * ‖Z‖ ≤ 1
    by_cases hz : ‖Z‖ = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ hz]
  obtain ⟨S, hS, hunit⟩ := exists_mpo_unit_factors (by omega) W
    (sumUnitProfile_zero r s) (sumUnitProfile_last r s) hn
  refine ⟨S, ?_, hunit⟩
  rw [hS, hW, hV]
  change Z = ‖Z‖ • (‖Z‖⁻¹ • Z)
  by_cases hz : Z = 0
  · simp [hz]
  · rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hz).ne', one_smul]

/-- Hermitian symmetrization doubles each interior bond cap and trace
removal adds one. Normalization keeps this cap, including at zero. -/
theorem unitCentered_has_mpoBondProfile {n d : ℕ} {r : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) :
    HasMpoBondProfile (fun i => 2*r i+1) (unitCentered (mpoMatrix T)) := by
  obtain ⟨Tadj, hTadj⟩ := exists_mpo_adjoint T
  obtain ⟨P, hP⟩ := exists_mpo_sum T Tadj
  obtain ⟨H, hH⟩ := exists_mpo_real_scale (1/2) P
  have hHerm : mpoMatrix H = hermitianPart (mpoMatrix T) := by
    rw [hH, hP, hTadj]
    rfl
  obtain ⟨I, hI⟩ := exists_mpo_identity (n+1) d
  obtain ⟨Is, hIs⟩ := exists_mpo_real_scale
    ((hermitianPart (mpoMatrix T)).trace.re / (Fintype.card (Fin (n+1) → Fin d) : ℝ)) I
  obtain ⟨Z, hZ⟩ := exists_mpo_sub H Is
  have hcenter : mpoMatrix Z = centeredHermitian (mpoMatrix T) := by
    rw [hZ, hHerm, hIs, hI]
    rfl
  obtain ⟨N, hN⟩ := exists_mpo_real_scale ‖centeredHermitian (mpoMatrix T)‖⁻¹ Z
  refine ⟨_, sumUnitProfile_zero _ _, sumUnitProfile_last _ _, ?_, N, ?_⟩
  · intro j
    change sumUnitProfile (sumUnitProfile r r) (fun _ => 1) j ≤ 2*r j+1
    by_cases hz : j = 0
    · rw [hz, sumUnitProfile_zero]
      omega
    by_cases hl : j = Fin.last (n+1)
    · rw [hl, sumUnitProfile_last]
      omega
    rw [sumUnitProfile_internal _ _ j hz hl, sumUnitProfile_internal _ _ j hz hl]
    omega
  · rw [hN, hcenter]
    rfl

/-- A uniform bond cap R becomes at most 2R+1 under centering. -/
theorem unitCentered_has_mpoBondCap {n d R : ℕ} {r : Fin (n+2) → ℕ}
    (T : MpoFactors (n+1) d r) (hr : ∀ i, r i ≤ R) :
    HasMpoBondCap (2*R+1) (unitCentered (mpoMatrix T)) :=
  (unitCentered_has_mpoBondProfile T).mono (fun i => by have := hr i; omega)

end QatlibQuantumMeasurement.Papers.MpoTomog24
