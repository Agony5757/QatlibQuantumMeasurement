module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Necessary criterion for approximate recoverability (arXiv:1705.06749v1)

This file formalizes the scalar arithmetic skeleton of the necessary criterion for approximate
state recovery of Sutter and Renner. Quantum states and recovery maps stay implicit: the file
works with the entropic functionals themselves (conditional entropy, conditional mutual
information, relative and max-relative entropy, trace distance, binary entropy) and proves the
numerical identities and inequalities that the paper derives for them.

Concretely, `I(A : C|B)`, `D(rho_ABC ‖ R(rho_AB))` and `Lambda_max(rho_AB ‖ R_{B to B})` are
treated as real numbers, and the theorems below state the implications between Eqs. (4), (5),
(9)-(16), (18)-(20), (22)-(24), (26)-(27), (29), (31) and (35) of the fixed edition.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ApproxRecov17

/-! ### Entropic functionals -/

/-- The conditional entropy `H(A|B) = H(AB) - H(B)`, cf. the definition after Eq. (2). -/
public noncomputable def conditionalEntropy (hJoint hMarg : ℝ) : ℝ := hJoint - hMarg

/-- The conditional mutual information `I(A : C|B) = H(AB) + H(BC) - H(B) - H(ABC)`, as
defined after Eq. (2) of the fixed edition. -/
public noncomputable def conditionalMutualInformation (hAB hBC hB hABC : ℝ) : ℝ :=
  hAB + hBC - hB - hABC

/-- The binary entropy `h(x) = -x log x - (1 - x) log (1 - x)` of Eq. (1.3), used in Eq. (25). -/
public noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- The trace distance `Δ(τ, ω) = (1/2) ‖τ - ω‖₁`, expressed through the trace norm of the
difference, as introduced before Eq. (24). -/
public noncomputable def traceDistance (traceNormDiff : ℝ) : ℝ := traceNormDiff / 2

/-- The min-relative entropy `Dmin(ρ‖σ) = -log F(ρ, σ)`, Eq. (29). -/
public noncomputable def minRelativeEntropy (fidelity : ℝ) : ℝ := -Real.log fidelity

/-- Eq. (9): `τ` is invariant under the map `E`, i.e. `E τ = τ`. -/
public def InvariantPoint {α : Type*} (E : α → α) (tau : α) : Prop := E tau = tau

/-- Eq. (10): the set of values `Dmax(ρ‖τ)` over the invariant states `τ`; the `Λmax`-quantity
is its infimum. -/
public def lambdaMaxValueSet {α : Type*} (E : α → α) (dmax : α → α → ℝ) (rho : α) : Set ℝ :=
  {v | ∃ tau, InvariantPoint E tau ∧ v = dmax rho tau}

/-- A recovery map `R` is read only on `B` when tracing out `C` undoes it, `trC (R X) = X`;
this is the hypothesis discussed around Eqs. (13) and (19). -/
public def ReadOnlyOnB {α β : Type*} (trC : β → α) (R : α → β) : Prop := ∀ X, trC (R X) = X

/-! ### Elementary properties of the functionals -/

/-- Eq. (25): `h(0) = 0` for the binary entropy of Eq. (1.3). -/
public theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

/-- Eq. (25): `h(1) = 0` for the binary entropy of Eq. (1.3). -/
public theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

/-- The trace distance of Eq. (24) is nonnegative, being half of a trace norm. -/
public theorem traceDistance_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ traceDistance x := by
  unfold traceDistance
  linarith

/-! ### The entropic identities behind Eqs. (14) and (24) -/

/-- `I(A : C|B) = H(A|B) - H(A|BC)`, the identity behind Eqs. (14) and (24). -/
public theorem conditionalMutualInformation_eq_conditionalEntropy_sub
    (hAB hBC hB hABC : ℝ) :
    conditionalMutualInformation hAB hBC hB hABC
      = conditionalEntropy hAB hB - conditionalEntropy hABC hBC := by
  unfold conditionalMutualInformation conditionalEntropy
  ring

/-- Eq. (24): the data-processing inequality gives `H(A|B)_ρ ≤ H(A|BC)_σ`, hence
`I(A : C|B)_ρ ≤ H(A|BC)_σ - H(A|BC)_ρ`. -/
public theorem conditionalMutualInformation_le_conditionalEntropy_diff
    (hAB hBC hB hABC hABCsigma : ℝ)
    (h : conditionalEntropy hAB hB ≤ hABCsigma) :
    conditionalMutualInformation hAB hBC hB hABC
      ≤ hABCsigma - conditionalEntropy hABC hBC := by
  rw [conditionalMutualInformation_eq_conditionalEntropy_sub]
  linarith

/-- Eq. (14): if `H(A|B)_ρ ≤ H(A|BC)_σ ≤ H(A|B)_σ = H(A|B)_ρ`, then the recovery output `σ`
has vanishing conditional mutual information, `I(A : C|B)_σ = 0`. -/
public theorem conditionalMutualInformation_eq_zero_of_pinched
    (hAB hBC hB hABC : ℝ)
    (h1 : conditionalEntropy hAB hB ≤ conditionalEntropy hABC hBC)
    (h2 : conditionalEntropy hABC hBC ≤ conditionalEntropy hAB hB) :
    conditionalMutualInformation hAB hBC hB hABC = 0 := by
  rw [conditionalMutualInformation_eq_conditionalEntropy_sub]
  linarith

/-! ### The main inequality (12) and its specializations -/

/-- Eq. (12), in rearranged form: `I(A : C|B)_ρ - Λmax(ρ_AB‖R_{B to B}) ≤ D` implies
`I(A : C|B)_ρ ≤ D + Λmax`. -/
public theorem cmi_le_relEnt_add_lambdaMax
    (cmi relEnt lambdaMax : ℝ) (h : cmi - lambdaMax ≤ relEnt) :
    cmi ≤ relEnt + lambdaMax := by
  linarith

/-- Eq. (13): if the recovery map is read only on `B`, so that `Λmax(ρ_AB‖R_{B to B}) = 0`,
the bound (12) reduces to `D(ρ_ABC‖R(ρ_AB)) ≥ I(A : C|B)_ρ`. -/
public theorem cmi_le_relEnt_of_lambdaMax_eq_zero
    (cmi relEnt lambdaMax : ℝ) (hzero : lambdaMax = 0)
    (h : cmi - lambdaMax ≤ relEnt) :
    cmi ≤ relEnt := by
  linarith

/-- Eqs. (18) and (19): for a classical state `I(A : C|B)_ρ = D(ρ_ABC‖T(ρ_AB))` and
`Λmax(ρ_AB‖T_{B to B}) = 0`, so the right-hand side of (16) is attained with equality. -/
public theorem relEnt_eq_cmi_sub_lambdaMax_of_classical
    (cmi relEnt lambdaMax : ℝ) (hclassical : cmi = relEnt) (hzero : lambdaMax = 0) :
    relEnt = cmi - lambdaMax := by
  linarith

/-- Eqs. (15) and (16): the measured relative entropy is bounded above by the conditional
mutual information and hence by `D + Λmax` for every recovery map. -/
public theorem measuredRelEnt_le_relEnt_add_lambdaMax
    (measRelEnt cmi relEnt lambdaMax : ℝ)
    (hmeasured : measRelEnt ≤ cmi) (hmain : cmi ≤ relEnt + lambdaMax) :
    measRelEnt ≤ relEnt + lambdaMax :=
  le_trans hmeasured hmain

/-- Eqs. (5) and (4): since `DM(τ‖ω) ≥ -log F(τ, ω)`, the measured-relative-entropy bound (5)
implies the fidelity bound (4), `I(A : C|B)_ρ ≥ -log F(ρ_ABC, R(ρ_AB))`. -/
public theorem neg_log_fidelity_le_cmi
    (fidelity cmi measRelEnt : ℝ)
    (hmeasured : -Real.log fidelity ≤ measRelEnt) (hmain : measRelEnt ≤ cmi) :
    -Real.log fidelity ≤ cmi :=
  le_trans hmeasured hmain

/-! ### Section 2: triangle-like inequality and the entropy sandwich -/

/-- Lemma 2.1 (Eq. (35)), combined with the limit `lim Dα = D` of Eq. (33):
`Dα(ρ‖σ) ≤ Dα(ρ‖ω) + Dmax(ω‖σ)` and `Dα(ρ‖ω) ≤ D(ρ‖ω)` yield
`Dα(ρ‖σ) ≤ D(ρ‖ω) + Dmax(ω‖σ)`. -/
public theorem renyi_triangle_le_relEnt
    (dAlphaSigma dAlphaOmega dRelOmega dmaxOmegaSigma : ℝ)
    (htriangle : dAlphaSigma ≤ dAlphaOmega + dmaxOmegaSigma)
    (hlimit : dAlphaOmega ≤ dRelOmega) :
    dAlphaSigma ≤ dRelOmega + dmaxOmegaSigma := by
  linarith

/-- Eq. (31) together with Eq. (29): `Dmin(ρ‖σ) = -log F(ρ, σ) ≤ D(ρ‖σ) ≤ Dmax(ρ‖σ)`. -/
public theorem minRelativeEntropy_le_maxRelativeEntropy
    (fidelity relEnt dmax : ℝ) (hmin : minRelativeEntropy fidelity ≤ relEnt)
    (hrel : relEnt ≤ dmax) :
    minRelativeEntropy fidelity ≤ dmax :=
  le_trans hmin hrel

/-! ### Necessity of the `Λmax`-term, Eqs. (20), (22) and (23) -/

/-- Eqs. (22) and (23): a max-relative entropy below half of the conditional mutual
information forces a violation of the bound obtained by replacing `Λmax(ρ_AB‖R_{B to B})`
with `Dmax(ρ_AB‖R_{B to B}(ρ_AB))`, namely `D < I - Dmax`. -/
public theorem relEnt_lt_cmi_sub_dmax
    (relEnt cmi dmax : ℝ) (hmono : relEnt ≤ dmax) (hsmall : 2 * dmax < cmi) :
    relEnt < cmi - dmax := by
  linarith

/-- Eq. (20): the construction of Section 4.1 gives `κ Dmax(ρ_ABC‖R(ρ_AB)) < I(A : C|B)_ρ`
for every constant `κ < ∞`, so a state whose relative entropy is dominated by that
max-relative entropy satisfies `D < I / κ`. -/
public theorem relEnt_lt_cmi_div_kappa
    (relEnt cmi dmax kappa : ℝ) (hkappa : 0 < kappa)
    (hmono : relEnt ≤ dmax) (hsmall : dmax * kappa < cmi) :
    relEnt < cmi / kappa := by
  have hlt : dmax < cmi / kappa := by
    rw [lt_div_iff₀ hkappa]
    linarith
  linarith

/-! ### The dimension-dependent lower bound, Eqs. (26) and (27) -/

/-- Eq. (27): the square-root form (26) of the improved Alicki-Fannes inequality, together
with Pinsker's inequality `D(ρ‖σ) ≥ Δ²/(2 log 2)`, implies
`D(ρ‖σ) ≥ I(A : C|B)_ρ^4 / (32 (log 2) (log (dim A) + 1)^4)`, where `L = log (dim A) + 1`
is the dimension-dependent factor of (26). -/
public theorem relEnt_ge_cmi_pow_four
    (cmi relEnt Delta L : ℝ)
    (hDelta : 0 ≤ Delta) (hL : 0 < L) (hcmi : 0 ≤ cmi)
    (hFannes : cmi ≤ 2 * Real.sqrt Delta * L)
    (hPinsker : Delta ^ 2 / (2 * Real.log 2) ≤ relEnt) :
    cmi ^ 4 / (32 * Real.log 2 * L ^ 4) ≤ relEnt := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL4 : 0 < L ^ 4 := pow_pos hL 4
  have hsqrt : Real.sqrt Delta ^ 2 = Delta := Real.sq_sqrt hDelta
  have hroot : 0 ≤ 2 * Real.sqrt Delta * L := by positivity
  have hsquare : cmi ^ 2 ≤ 4 * Delta * L ^ 2 := by
    have h1 : cmi * cmi ≤ (2 * Real.sqrt Delta * L) * (2 * Real.sqrt Delta * L) :=
      mul_le_mul hFannes hFannes hcmi hroot
    nlinarith [h1, hsqrt]
  have hfour : cmi ^ 4 ≤ 16 * Delta ^ 2 * L ^ 4 := by
    have h1 : cmi ^ 2 * cmi ^ 2 ≤ (4 * Delta * L ^ 2) * (4 * Delta * L ^ 2) :=
      mul_le_mul hsquare hsquare (by positivity) (by positivity)
    nlinarith [h1]
  have hpin : Delta ^ 2 ≤ 2 * Real.log 2 * relEnt := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * Real.log 2)] at hPinsker
    nlinarith [hPinsker]
  have hscaled : 16 * Delta ^ 2 * L ^ 4 ≤ 32 * Real.log 2 * relEnt * L ^ 4 := by
    have h1 : Delta ^ 2 * L ^ 4 ≤ (2 * Real.log 2 * relEnt) * L ^ 4 :=
      mul_le_mul_of_nonneg_right hpin (le_of_lt hL4)
    nlinarith [h1]
  have hden : 0 < 32 * Real.log 2 * L ^ 4 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [hfour, hscaled]

/-! ### The `Λmax`-quantity of Eqs. (9)-(11) and the read-only case of Eq. (19) -/

/-- Eqs. (9)-(11): if `ρ` is invariant under `E` and `Dmax(ρ‖ρ) = 0`, then the value set of
Eq. (10) has least element `0`, i.e. `Λmax(ρ‖E) = 0` whenever `E ρ = ρ`. -/
public theorem isLeast_lambdaMaxValueSet_zero
    {α : Type*} (E : α → α) (dmax : α → α → ℝ) (rho : α)
    (hinv : InvariantPoint E rho) (hself : dmax rho rho = 0)
    (hnonneg : ∀ tau, InvariantPoint E tau → 0 ≤ dmax rho tau) :
    IsLeast (lambdaMaxValueSet E dmax rho) 0 := by
  refine ⟨⟨rho, hinv, hself.symm⟩, ?_⟩
  rintro v ⟨tau, htau, rfl⟩
  exact hnonneg tau htau

/-- Eq. (11), converse direction: if `Λmax(ρ‖E) = 0`, then the infimum of Eq. (10) is attained
at an invariant state, `∃ τ, E τ = τ ∧ Dmax(ρ‖τ) ≤ 0`. -/
public theorem exists_invariant_of_isLeast_zero
    {α : Type*} (E : α → α) (dmax : α → α → ℝ) (rho : α)
    (h : IsLeast (lambdaMaxValueSet E dmax rho) 0) :
    ∃ tau, InvariantPoint E tau ∧ dmax rho tau ≤ 0 := by
  obtain ⟨tau, htau, hzero⟩ := h.1
  exact ⟨tau, htau, le_of_eq hzero.symm⟩

/-- Eqs. (13) and (19): a recovery map that is read only on `B`, `trC ∘ R = id`, leaves
`ρ_AB` invariant, so the `Λmax`-term of Eq. (12) vanishes. -/
public theorem isLeast_lambdaMaxValueSet_zero_of_readOnly
    {α β : Type*} (trC : β → α) (R : α → β) (dmax : α → α → ℝ) (rho : α)
    (hRO : ReadOnlyOnB trC R) (hself : dmax rho rho = 0)
    (hnonneg : ∀ tau, InvariantPoint (fun X => trC (R X)) tau → 0 ≤ dmax rho tau) :
    IsLeast (lambdaMaxValueSet (fun X => trC (R X)) dmax rho) 0 := by
  refine ⟨⟨rho, hRO rho, hself.symm⟩, ?_⟩
  rintro v ⟨tau, htau, rfl⟩
  exact hnonneg tau htau

end QatlibQuantumMeasurement.Papers.ApproxRecov17
