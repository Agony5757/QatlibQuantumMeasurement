module

import QatlibQuantumMeasurement.Papers.IterState07.IterativeStateDet
import QatlibQuantumMeasurement.Papers.IterState07.RayImposition

/-!
# Ordinary consumer for `IterState07` (`0712.4018v1`)

Exercises the ray metric (Eqs. 1–5), Physical Imposition Operator `T_A^Φ` (Eqs. 6–10),
Phase Imposition Operator `P_A^Φ` (Eqs. 11–12), and the spin-1 Pauli-partner theorem
(Eqs. 13–19) including the two erratum characterizations.
-/

namespace IterState07Consumer

open QatlibQuantumMeasurement.Papers.IterState07
open scoped InnerProductSpace

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ψ Φ Χ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) (hΧ : ‖Χ‖ = 1) :
    rayDist Ψ Χ ≤ rayDist Ψ Φ + rayDist Φ Χ :=
  rayDist_triangle hΨ hΦ hΧ

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) :
    IsLeast {x : ℝ | ∃ α β : ℝ,
      ‖Complex.exp ((α : ℂ) * Complex.I) • Ψ - Complex.exp ((β : ℂ) * Complex.I) • Φ‖ = x}
      (rayDist Ψ Φ) :=
  rayDist_isLeast hΨ hΦ

example {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis ι ℂ H) {Φ : H} (hΦ : ‖Φ‖ = 1) (Ψ : H) :
    rayDist (physImpose b Φ Ψ) Ψ ≤ rayDist Ψ Φ ∧
    rayDist (phaseImpose b Φ Ψ) Φ ≤ rayDist Ψ Φ ∧
    rayDist (physImpose b Φ Ψ) Φ ≤
      2 * Real.sqrt (2 * (1 - Finset.univ.sup' Finset.univ_nonempty
        (fun k => Real.sqrt (‖⟪b k, Φ⟫_ℂ‖ ^ 2)))) :=
  ⟨rayDist_physImpose_le b Φ Ψ, rayDist_phaseImpose_le b Φ Ψ,
   rayDist_physImpose_target_le b hΦ Ψ⟩

example {a c : ℂ} (b : ℝ) (hz : (starRingEnd ℂ) a + c ≠ 0)
    (hcond : a.re = -c.re ∨ a.im = c.im ∨ ‖a‖ = ‖c‖) :
    spin1JxProbs (pauliPartnerA a c) (pauliPartnerC a c) b = spin1JxProbs a c b ∧
    spin1JyProbs (pauliPartnerA a c) (pauliPartnerC a c) b = spin1JyProbs a c b ∧
    spin1JzProbs (pauliPartnerA a c) (pauliPartnerC a c) b = spin1JzProbs a c b :=
  spin1_pauli_partner_same_distributions b hz hcond

example {a c : ℂ} (hz : (starRingEnd ℂ) a + c ≠ 0) :
    (pauliPartnerA a c = a ∧ pauliPartnerC a c = c) ↔ (a * c).im = 0 :=
  pauliPartner_eq_self_iff_im_mul_eq_zero hz

example (a : ℂ) (b : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let a' : ℂ := (s : ℂ) * Complex.I * (starRingEnd ℂ) a
    (spin1JxProbs a' (-(starRingEnd ℂ) a') b = spin1JxProbs a (-(starRingEnd ℂ) a) b ∧
     spin1JyProbs a' (-(starRingEnd ℂ) a') b = spin1JyProbs a (-(starRingEnd ℂ) a) b ∧
     spin1JzProbs a' (-(starRingEnd ℂ) a') b = spin1JzProbs a (-(starRingEnd ℂ) a) b) ↔
      a.re ^ 2 = a.im ^ 2 :=
  spin1_pauli_partner_zero_denom_imag_iff a b s hs

end IterState07Consumer
