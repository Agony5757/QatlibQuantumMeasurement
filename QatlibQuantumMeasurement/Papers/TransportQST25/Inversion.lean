module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Transport approach to two-qubit quantum state tomography

Formalization of the closed-form inversion formulas of J. Bourgeois, G. Blasi and
G. Haack, *Transport approach to two-qubit quantum state tomography*,
arXiv:2501.16819v1, pp. 2–3: Eqs. (4a)–(4b), (5), (6a)–(6c) and (8a)–(8b).
-/

namespace QatlibQuantumMeasurement.Papers.TransportQST25

@[expose] public section

noncomputable section

/-- Left current `I_L` of Eq. (4a): `γ_L^+ - Γ_L n_L`. -/
public def currentL (gLp gLm r10 r11 : ℝ) : ℝ :=
  gLp - (gLp + gLm) * (r10 + r11)

/-- Right current `I_R` of Eq. (4b): `γ_R^+ - Γ_R n_R`. -/
public def currentR (gRp gRm r01 r11 : ℝ) : ℝ :=
  gRp - (gRp + gRm) * (r01 + r11)

/-- Equal-time current cross-correlation `S_LR` of Eq. (5). -/
public def crossCorr (gLp gLm gRp gRm r10 r01 r11 : ℝ) : ℝ :=
  (gLp + gLm) * (gRp + gRm) * (r11 - (r10 + r11) * (r01 + r11))

/-- Eq. (6c): the doubly-occupied population recovered from `I_L`, `I_R` and `S_LR`. -/
public def r11Rec (gLp gLm gRp gRm IL IR S : ℝ) : ℝ :=
  (S + (gLp - IL) * (gRp - IR)) / ((gLp + gLm) * (gRp + gRm))

/-- Eq. (6a): `r01 = ((I_L + γ_L^-) (γ_R^+ - I_R) - S_LR) / (Γ_L Γ_R)`. -/
public def r01Rec (gLp gLm gRp gRm IL IR S : ℝ) : ℝ :=
  ((IL + gLm) * (gRp - IR) - S) / ((gLp + gLm) * (gRp + gRm))

/-- Eq. (6b): `r10 = ((γ_L^+ - I_L) (I_R + γ_R^-) - S_LR) / (Γ_L Γ_R)`. -/
public def r10Rec (gLp gLm gRp gRm IL IR S : ℝ) : ℝ :=
  ((gLp - IL) * (IR + gRm) - S) / ((gLp + gLm) * (gRp + gRm))

/-- Eqs. (6a)–(6c) with `r00` fixed by the trace property `Tr ρ = 1`. -/
public def r00Rec (gLp gLm gRp gRm IL IR S : ℝ) : ℝ :=
  1 - r01Rec gLp gLm gRp gRm IL IR S - r10Rec gLp gLm gRp gRm IL IR S
    - r11Rec gLp gLm gRp gRm IL IR S

/-- Eq. (4a) inverted: left occupation from the left current. -/
public theorem nL_reconstruction {gLp gLm r10 r11 IL : ℝ} (hL : gLp + gLm ≠ 0)
    (h : currentL gLp gLm r10 r11 = IL) :
    r10 + r11 = (gLp - IL) / (gLp + gLm) := by
  have hn : (gLp + gLm) * (r10 + r11) = gLp - IL := by
    have hcur : gLp - (gLp + gLm) * (r10 + r11) = IL := by
      simpa only [currentL] using h
    linarith
  field_simp [hL]
  linear_combination hn

/-- Eq. (4b) inverted: right occupation from the right current. -/
public theorem nR_reconstruction {gRp gRm r01 r11 IR : ℝ} (hR : gRp + gRm ≠ 0)
    (h : currentR gRp gRm r01 r11 = IR) :
    r01 + r11 = (gRp - IR) / (gRp + gRm) := by
  have hn : (gRp + gRm) * (r01 + r11) = gRp - IR := by
    have hcur : gRp - (gRp + gRm) * (r01 + r11) = IR := by
      simpa only [currentR] using h
    linarith
  field_simp [hR]
  linear_combination hn

/-- Eq. (5) inverted: `r11 = S_LR / (Γ_L Γ_R) + n_L n_R`. -/
public theorem r11_from_crossCorr {gLp gLm gRp gRm r10 r01 r11 S : ℝ}
    (hD : (gLp + gLm) * (gRp + gRm) ≠ 0)
    (h : crossCorr gLp gLm gRp gRm r10 r01 r11 = S) :
    r11 = S / ((gLp + gLm) * (gRp + gRm)) + (r10 + r11) * (r01 + r11) := by
  have hc : (gLp + gLm) * (gRp + gRm) * (r11 - (r10 + r11) * (r01 + r11)) = S := by
    simpa only [crossCorr] using h
  rw [← sub_eq_iff_eq_add, eq_div_iff hD]
  linear_combination hc

/-- Eqs. (6a)–(6c): unique closed-form recovery of the four populations. -/
public theorem populations_reconstruction
    {gLp gLm gRp gRm r00 r01 r10 r11 IL IR S : ℝ}
    (hL : gLp + gLm ≠ 0) (hR : gRp + gRm ≠ 0)
    (hIL : currentL gLp gLm r10 r11 = IL)
    (hIR : currentR gRp gRm r01 r11 = IR)
    (hS : crossCorr gLp gLm gRp gRm r10 r01 r11 = S)
    (htr : r00 + r01 + r10 + r11 = 1) :
    r11 = r11Rec gLp gLm gRp gRm IL IR S ∧
    r01 = r01Rec gLp gLm gRp gRm IL IR S ∧
    r10 = r10Rec gLp gLm gRp gRm IL IR S ∧
    r00 = r00Rec gLp gLm gRp gRm IL IR S := by
  have hD : (gLp + gLm) * (gRp + gRm) ≠ 0 := mul_ne_zero hL hR
  have hnL : (gLp + gLm) * (r10 + r11) = gLp - IL := by
    have hcur : gLp - (gLp + gLm) * (r10 + r11) = IL := by
      simpa only [currentL] using hIL
    linarith
  have hnR : (gRp + gRm) * (r01 + r11) = gRp - IR := by
    have hcur : gRp - (gRp + gRm) * (r01 + r11) = IR := by
      simpa only [currentR] using hIR
    linarith
  have hcorr : (gLp + gLm) * (gRp + gRm) * (r11 - (r10 + r11) * (r01 + r11)) = S := by
    simpa only [crossCorr] using hS
  have hcross :
      (gLp - IL) * (gRp - IR)
        = (gLp + gLm) * (gRp + gRm) * ((r10 + r11) * (r01 + r11)) := by
    rw [← hnL, ← hnR]
    ring
  have h11 : r11 * ((gLp + gLm) * (gRp + gRm)) = S + (gLp - IL) * (gRp - IR) := by
    calc r11 * ((gLp + gLm) * (gRp + gRm))
        = (gLp + gLm) * (gRp + gRm) * (r11 - (r10 + r11) * (r01 + r11))
            + (gLp + gLm) * (gRp + gRm) * ((r10 + r11) * (r01 + r11)) := by
          ring
      _ = S + (gLp - IL) * (gRp - IR) := by
          rw [hcorr, hcross]
  have h01 : r01 * ((gLp + gLm) * (gRp + gRm)) = (IL + gLm) * (gRp - IR) - S := by
    have hsub : (gRp + gRm) * r01 = (gRp - IR) - (gRp + gRm) * r11 := by
      linear_combination hnR
    calc r01 * ((gLp + gLm) * (gRp + gRm))
        = (gLp + gLm) * ((gRp + gRm) * r01) := by
          ring
      _ = (gLp + gLm) * ((gRp - IR) - (gRp + gRm) * r11) := by
          rw [hsub]
      _ = (gLp + gLm) * (gRp - IR) - r11 * ((gLp + gLm) * (gRp + gRm)) := by
          ring
      _ = (gLp + gLm) * (gRp - IR) - (S + (gLp - IL) * (gRp - IR)) := by
          rw [h11]
      _ = (IL + gLm) * (gRp - IR) - S := by
          ring
  have h10 : r10 * ((gLp + gLm) * (gRp + gRm)) = (gLp - IL) * (IR + gRm) - S := by
    have hsub : (gLp + gLm) * r10 = (gLp - IL) - (gLp + gLm) * r11 := by
      linear_combination hnL
    calc r10 * ((gLp + gLm) * (gRp + gRm))
        = (gRp + gRm) * ((gLp + gLm) * r10) := by
          ring
      _ = (gRp + gRm) * ((gLp - IL) - (gLp + gLm) * r11) := by
          rw [hsub]
      _ = (gLp - IL) * (gRp + gRm) - r11 * ((gLp + gLm) * (gRp + gRm)) := by
          ring
      _ = (gLp - IL) * (gRp + gRm) - (S + (gLp - IL) * (gRp - IR)) := by
          rw [h11]
      _ = (gLp - IL) * (IR + gRm) - S := by
          ring
  have hr11 : r11 = r11Rec gLp gLm gRp gRm IL IR S := by
    simp only [r11Rec]
    field_simp [hL, hR, hD]
    nlinarith [h11]
  have hr01 : r01 = r01Rec gLp gLm gRp gRm IL IR S := by
    simp only [r01Rec]
    field_simp [hL, hR, hD]
    nlinarith [h01]
  have hr10 : r10 = r10Rec gLp gLm gRp gRm IL IR S := by
    simp only [r10Rec]
    field_simp [hL, hR, hD]
    nlinarith [h10]
  have hr00 : r00 = r00Rec gLp gLm gRp gRm IL IR S := by
    simp only [r00Rec]
    linarith [htr, hr11, hr01, hr10]
  exact ⟨hr11, hr01, hr10, hr00⟩

/-- Uniqueness of the population inversion for Eqs. (6a)–(6c). -/
public theorem populations_unique
    {gLp gLm gRp gRm r00 r01 r10 r11 r00' r01' r10' r11' IL IR S : ℝ}
    (hL : gLp + gLm ≠ 0) (hR : gRp + gRm ≠ 0)
    (hIL : currentL gLp gLm r10 r11 = IL)
    (hIR : currentR gRp gRm r01 r11 = IR)
    (hS : crossCorr gLp gLm gRp gRm r10 r01 r11 = S)
    (htr : r00 + r01 + r10 + r11 = 1)
    (hIL' : currentL gLp gLm r10' r11' = IL)
    (hIR' : currentR gRp gRm r01' r11' = IR)
    (hS' : crossCorr gLp gLm gRp gRm r10' r01' r11' = S)
    (htr' : r00' + r01' + r10' + r11' = 1) :
    r00 = r00' ∧ r01 = r01' ∧ r10 = r10' ∧ r11 = r11' := by
  obtain ⟨h1, h2, h3, h4⟩ := populations_reconstruction hL hR hIL hIR hS htr
  obtain ⟨h1', h2', h3', h4'⟩ := populations_reconstruction hL hR hIL' hIR' hS' htr'
  exact ⟨h4.trans h4'.symm, h2.trans h2'.symm, h3.trans h3'.symm, h1.trans h1'.symm⟩

/-- Consistency of Eqs. (6a)–(6c): reconstructed populations reproduce `I_L`,
`I_R`, `S_LR` and trace one. -/
public theorem reconstruction_reproduces
    {gLp gLm gRp gRm IL IR S : ℝ} (hL : gLp + gLm ≠ 0) (hR : gRp + gRm ≠ 0) :
    currentL gLp gLm (r10Rec gLp gLm gRp gRm IL IR S) (r11Rec gLp gLm gRp gRm IL IR S)
        = IL ∧
    currentR gRp gRm (r01Rec gLp gLm gRp gRm IL IR S) (r11Rec gLp gLm gRp gRm IL IR S)
        = IR ∧
    crossCorr gLp gLm gRp gRm (r10Rec gLp gLm gRp gRm IL IR S)
        (r01Rec gLp gLm gRp gRm IL IR S) (r11Rec gLp gLm gRp gRm IL IR S) = S ∧
    r00Rec gLp gLm gRp gRm IL IR S + r01Rec gLp gLm gRp gRm IL IR S
        + r10Rec gLp gLm gRp gRm IL IR S + r11Rec gLp gLm gRp gRm IL IR S = 1 := by
  have hD : (gLp + gLm) * (gRp + gRm) ≠ 0 := mul_ne_zero hL hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [currentL, r10Rec, r11Rec]
    field_simp [hL, hR, hD]
    ring
  · simp only [currentR, r01Rec, r11Rec]
    field_simp [hL, hR, hD]
    ring
  · simp only [crossCorr, r10Rec, r01Rec, r11Rec]
    field_simp [hL, hR, hD]
    ring
  · simp only [r00Rec]
    ring

/-- The current-derivative combination in Eq. (8a). -/
public def derivComboMinus (gLp gLm gRp gRm dIL IL dIR IR : ℝ) : ℝ :=
  dIL / (gLp + gLm) + IL - dIR / (gRp + gRm) - IR

/-- The current-derivative combination in Eq. (8b). -/
public def derivComboPlus (gLp gLm gRp gRm dIL IL dIR IR : ℝ) : ℝ :=
  dIL / (gLp + gLm) + IL + dIR / (gRp + gRm) + IR

/-- Imaginary part of the coherence `α = ⟨01|ρ̂|10⟩` recovered from Eq. (8a). -/
public def imAlpha (gres u : ℝ) : ℝ :=
  -(u / (4 * gres))

/-- Imaginary part of the coherence `β = ⟨00|ρ̂|11⟩` recovered from Eq. (8b). -/
public def imBeta (goff u : ℝ) : ℝ :=
  -(u / (4 * goff))

/-- Eq. (8a) inverted. -/
public theorem imAlpha_reconstruction
    {gLp gLm gRp gRm dIL IL dIR IR gres a : ℝ} (hg : gres ≠ 0)
    (h : -4 * gres * a = derivComboMinus gLp gLm gRp gRm dIL IL dIR IR) :
    a = imAlpha gres (derivComboMinus gLp gLm gRp gRm dIL IL dIR IR) := by
  have h4 : (4 : ℝ) * gres ≠ 0 := mul_ne_zero (by norm_num) hg
  have hT : derivComboMinus gLp gLm gRp gRm dIL IL dIR IR = -4 * gres * a := h.symm
  simp only [imAlpha, hT]
  field_simp [hg, h4]

/-- Eq. (8b) inverted. -/
public theorem imBeta_reconstruction
    {gLp gLm gRp gRm dIL IL dIR IR goff b : ℝ} (hg : goff ≠ 0)
    (h : -4 * goff * b = derivComboPlus gLp gLm gRp gRm dIL IL dIR IR) :
    b = imBeta goff (derivComboPlus gLp gLm gRp gRm dIL IL dIR IR) := by
  have h4 : (4 : ℝ) * goff ≠ 0 := mul_ne_zero (by norm_num) hg
  have hT : derivComboPlus gLp gLm gRp gRm dIL IL dIR IR = -4 * goff * b := h.symm
  simp only [imBeta, hT]
  field_simp [hg, h4]

/-- Consistency of the closed form of Eq. (8a). -/
public theorem imAlpha_spec {gres u : ℝ} (hg : gres ≠ 0) :
    -4 * gres * imAlpha gres u = u := by
  have h4 : (4 : ℝ) * gres ≠ 0 := mul_ne_zero (by norm_num) hg
  simp only [imAlpha]
  field_simp [hg, h4]

/-- Consistency of the closed form of Eq. (8b). -/
public theorem imBeta_spec {goff u : ℝ} (hg : goff ≠ 0) :
    -4 * goff * imBeta goff u = u := by
  simp only [imBeta]
  field_simp [hg]

end

end

end QatlibQuantumMeasurement.Papers.TransportQST25
