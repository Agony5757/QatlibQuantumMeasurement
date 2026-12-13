module

import Mathlib.Tactic.NormNum
import QatlibQuantumMeasurement.Papers.ParamQST24.InducedNormsAndRecovery
import QatlibQuantumMeasurement.Papers.ParamQST24.SupportAndApplications

open QatlibQuantumMeasurement.Papers.ParamQST24
open scoped ComplexOrder

/-! Ordinary consumer exercising the compiled public API of `ParamQST24` across both
`InducedNormsAndRecovery` (Secs. II–V, VIII, App. A, errata `e001`/`e004`) and
`SupportAndApplications` (Secs. VI–VII, Apps. B–E, errata `e002`/`e003`). -/

/-- Induced norm, Parseval's identity (Lemma 5), and operator-matrix inequality (Eq. 30). -/
example {d : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (A : Matrix M N ℂ) (α : N → Matrix (Fin d) (Fin d) ℂ) :
    inducedVecTwo Observe (opVecMul A α) ≤ matOpNorm A * inducedVecTwo Observe α :=
  inducedVecTwo_opVecMul_le hObs A α

/-- RIP pseudoinverse operator-norm bound (Lemma 11). -/
example {M Λ : Type*} [Fintype M] [Fintype Λ] [DecidableEq Λ]
    {A : Matrix M Λ ℂ} {s : ℕ} {Δ : ℝ} (hM : 0 < Fintype.card M)
    (hRIP : HasRIP (((1 / Real.sqrt (Fintype.card M) : ℝ) : ℂ) • A) s Δ)
    (hΔhalf : Δ ≤ 1 / 2) (S : Finset Λ) (hS : S.card ≤ s) :
    matOpNorm (colPinv A S) ≤ Real.sqrt (6 / (Fintype.card M : ℝ)) :=
  let h := pseudoinverse_opNorm_lemma11 hM hRIP hΔhalf S hS
  h.1.trans (h.2.1.trans h.2.2)

/-- Full recovery guarantee (Theorem 13) and Eq. (76) prefactor bound `32 / 3 ≤ 11`. -/
example {d : ℕ} {Ω X M Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype M] [Fintype Λ] [DecidableEq Λ]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (μ : MeasureTheory.Measure X)
    {Observe : Set (Matrix (Fin d) (Fin d) ℂ)} (hObs : IsBoundedObsSet Observe)
    (φ : Λ → X → ℂ)
    (hint : ∀ j k : Λ, MeasureTheory.Integrable (fun x => star (φ j x) * φ k x) μ)
    (horth : ∀ j k : Λ, ∫ x, star (φ j x) * φ k x ∂μ = if j = k then 1 else 0)
    (A : Ω → Matrix M Λ ℂ) (η : M → Ω → Matrix (Fin d) (Fin d) ℂ)
    (α : Λ → Matrix (Fin d) (Fin d) ℂ)
    {ε δ : ℝ} (hM : 0 < Fintype.card M) (hΛ : 0 < Fintype.card Λ) (hε0 : 0 ≤ ε)
    (hRIP_prob : P.real {ω | ¬ HasRIP (((1 / Real.sqrt (Fintype.card M) : ℝ) : ℂ) • A ω)
        (2 * Fintype.card Λ) (1 / 2)} ≤ δ / 2)
    (hTomo_prob : ∀ i : M, P.real {ω | ε / Real.sqrt 6 < inducedNorm Observe (η i ω)} ≤
        δ / (2 * (Fintype.card M : ℝ))) :
    let ρ : X → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ k : Λ, φ k x • α k
    let ρHat : Ω → X → Matrix (Fin d) (Fin d) ℂ := fun ω x =>
      let ρObs := fun i => opVecMul (A ω) α i + η i ω
      let αHatS := opVecMul (colPinv (A ω) Finset.univ) ρObs
      ∑ k : (Finset.univ : Finset Λ), φ k.1 x • αHatS k
    P.real {ω | ¬ (inducedFunL2 μ Observe (fun x => ρ x - ρHat ω x) ≤ ε)} ≤ δ :=
  (full_recovery_theorem13 P μ hObs φ hint horth A η α hM hΛ hε0 hRIP_prob hTomo_prob).1

/-- Confirmed Erratum `e001` (App. A Eq. A6: `x / (1 - x) ≤ x` fails on `(0, 1/2]`)
and Confirmed Erratum `e004` (Sec. VIII Eq. 162: missing transpose on `P` in Choi–PTM identity). -/
example : (1 / 2 : ℝ) / (1 - 1 / 2) > 1 / 2 :=
  imperfect_sparsity_erratum_eqA6.1 (1 / 2) (by norm_num) (by norm_num)

example := choi_pauli_transfer_erratum_eq162

/-- Support identification (Eq. B6, flatness bounds Eq. 116) and
Confirmed Erratum `e002` (App. B Eqs. 106/B2/B4 missing square & factor of 4). -/
example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| :=
  sqrt_abs_sub_le_eqB6 ha hb

example := hoeffding_erratum_e002

example {d : ℕ} (hd : 0 < d) {v : Fin d → ℂ} (hv : v ≠ 0) :
    (1 : ℝ) / Real.sqrt d ≤ flatnessConst v ∧ flatnessConst v ≤ 1 :=
  ⟨(flatness_bounds_eq116 hd hv).2.2.1, (flatness_bounds_eq116 hd hv).2.2.2⟩

/-- NMR Lemma 18 (singularity-free projector off-diagonal trace-norm bound). -/
example {d : ℕ} {P P' ρ : Matrix (Fin d) (Fin d) ℂ}
    (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    (hP'_herm : P'.IsHermitian) (hP'_idem : P' * P' = P')
    (hρ : ρ.PosSemidef) :
    (P * ρ * P').traceNorm ≤
      Real.sqrt ((min P.rank P'.rank : ℝ) * (P * ρ * P).traceNorm * (P' * ρ * P').traceNorm) :=
  projector_offdiag_traceNorm_lemma18 hP_herm hP_idem hP'_herm hP'_idem hρ

/-- Fermionic Chebyshev–Bessel results (Eqs. E2–E15, Lemmas 20 & 21, Eqs. 149–150) and
Confirmed Erratum `e003` (`i^k` vs `(-i)^k` sign error in Eq. 143 / Lemma 20). -/
example (k : ℕ) (ω : ℝ) (hk : 1 ≤ k) :
    ‖besselJ k ω‖ ≤ (Real.exp 1 * |ω| / (2 * (k : ℝ))) ^ k :=
  besselJ_bound_eqE15_and_stirling_lemma21.2.2 k ω hk

example (ω t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ =>
      (-Complex.I) ^ k * (chebXi k : ℂ) * besselJ k ω * (chebNormT k t : ℂ))
      (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) :=
  chebyshev_expansion_lemma20_and_erratum_e003.1 ω t ht

example :
    Complex.exp (Complex.I * (1 : ℂ) * (1 : ℂ)) ≠
      Complex.exp (-Complex.I * (1 : ℂ) * (1 : ℂ)) ∧
    besselJ 1 1 ≠ 0 :=
  ⟨chebyshev_expansion_lemma20_and_erratum_e003.2.2.1,
   chebyshev_expansion_lemma20_and_erratum_e003.2.2.2.1⟩

example (n R : ℕ) (ωmax : ℝ) (ω a : ℕ → ℝ)
    (hω_bound : ∀ k, |ω k| ≤ ωmax) (ha_nn : ∀ k, 0 ≤ a k)
    (ha_bound : ∀ k, 1 ≤ k → a k ≤ (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2) * ‖besselJ k (ω k)‖)
    (hR_freq : Real.exp 1 * ωmax ≤ (R : ℝ) + 1) :
    (∑' k : ℕ, if R < k then a k else 0) ≤ (2 : ℝ) ^ (2 * (n : ℝ) + 1 / 2 - (R : ℝ)) :=
  (fermionic_chebyshev_tail_eq149_eq150 n R ωmax ω a hω_bound ha_nn ha_bound hR_freq).2.1.2
