module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Qatlib.Concepts.Optimization.Semidefinite.MatrixWeights.WeightsCore
public import QatlibQuantumMeasurement.Papers.OnlineQST18.MatrixMegRegret
public import QuantumInfo.Entropy.Relative
public import QuantumInfo.Entropy.VonNeumann

@[expose] public section

/-!
# Youssry, Ferrie & Tomamichel (2018), arXiv:1807.01852v2:
# MEG trajectory, Corollary 1 and the cumulative-loss bound behind Theorem 1

This module iterates the normalized matrix-exponentiated-gradient update of Eqs. (12)–(14),
proves that every iterate is a state, derives Corollary 1 from Lemma 2 for the noiseless loss,
telescopes it into the cumulative-loss bound `η ∑_{t<T} L_t(ρ̂_t) ≤ D(ρ‖ρ̂_1) − D(ρ‖ρ̂_{T+1})`, and
bounds the initial potential by `log d` for the maximally mixed initial estimate `ρ̂_1 = I/d`,
giving `η ∑_{t<T} L_t(ρ̂_t) ≤ log d`. This is the first display in the proof of Theorem 1
(PDF p. 17). The noise model, Lemma 12 and the convergence in probability of Theorem 1 are
outside this module.
-/

namespace QatlibQuantumMeasurement.Papers.OnlineQST18

open scoped BigOperators ComplexOrder MatrixOrder
open Qatlib.Concepts.MatrixWeights.WeightsCore

/-- The MEG logarithm update is Hermitian for Hermitian inputs. -/
public theorem megLogUpdate_hermitian {D : ℕ} (G X : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ)
    (hG : G.IsHermitian) (hX : X.IsHermitian) : (megLogUpdate G X δ).IsHermitian := by
  exact hG.add (hX.smul (by simp [IsSelfAdjoint])) |>.sub
    ((Matrix.isHermitian_one (n := Fin D)).smul (by simp [IsSelfAdjoint]))

/-- One MEG step with learning rate `eta` on the squared loss with outcome `y`. -/
public noncomputable def megStep {D : ℕ} (G X : Matrix (Fin D) (Fin D) ℂ) (y eta : ℝ) :
    Matrix (Fin D) (Fin D) ℂ :=
  megLogUpdate G X (-2 * eta * ((Matrix.trace (NormedSpace.exp G * X)).re - y))

/-- The MEG trajectory of logarithms: `G_0` is the initial logarithm and
`G_{t+1} = megStep G_t X_t y_t eta`. -/
public noncomputable def megTrajectory {D : ℕ} (G₀ : Matrix (Fin D) (Fin D) ℂ)
    (X : ℕ → Matrix (Fin D) (Fin D) ℂ) (y : ℕ → ℝ) (eta : ℝ) : ℕ → Matrix (Fin D) (Fin D) ℂ
  | 0 => G₀
  | t + 1 => megStep (megTrajectory G₀ X y eta t) (X t) (y t) eta

/-- Every logarithm along the MEG trajectory is Hermitian. -/
public theorem megTrajectory_hermitian {D : ℕ} {G₀ : Matrix (Fin D) (Fin D) ℂ}
    {X : ℕ → Matrix (Fin D) (Fin D) ℂ} {y : ℕ → ℝ} {eta : ℝ}
    (hG₀ : G₀.IsHermitian) (hX : ∀ t, (X t).IsHermitian) :
    ∀ t, (megTrajectory G₀ X y eta t).IsHermitian := by
  intro t
  induction t with
  | zero => exact hG₀
  | succ t ih =>
    exact megLogUpdate_hermitian _ _ _ ih (hX t)

/-- The MEG iterates `ρ̂_t = exp G_t` are positive-semidefinite unit-trace states. -/
public theorem megTrajectory_density {D : ℕ} (hD : 0 < D) {G₀ : Matrix (Fin D) (Fin D) ℂ}
    {X : ℕ → Matrix (Fin D) (Fin D) ℂ} {y : ℕ → ℝ} {eta : ℝ}
    (hG₀ : G₀.IsHermitian) (hX : ∀ t, (X t).IsHermitian)
    (htr₀ : Matrix.trace (NormedSpace.exp G₀) = 1) (t : ℕ) :
    (NormedSpace.exp (megTrajectory G₀ X y eta t)).PosSemidef ∧
      Matrix.trace (NormedSpace.exp (megTrajectory G₀ X y eta t)) = 1 := by
  induction t with
  | zero => exact ⟨(mmw_exp_positive_trace D G₀ hD hG₀).1, htr₀⟩
  | succ t ih =>
    have h := megState_density hD (megTrajectory G₀ X y eta t) (X t)
      (-2 * eta * ((Matrix.trace (NormedSpace.exp (megTrajectory G₀ X y eta t) * X t)).re - y t))
      (megTrajectory_hermitian (y := y) (eta := eta) hG₀ hX t) (hX t)
    rw [megState_eq_exp] at h
    exact h

/-- **Corollary 1**: in the noiseless case `y_t = tr(ρ X_t)` the per-step bound of Lemma 2
reduces to `η L_t(ρ̂_t) ≤ D(ρ‖ρ̂_t) − D(ρ‖ρ̂_{t+1})`. -/
public theorem megCorollary1 {D : ℕ} (hD : 0 < D)
    (ρ X : Matrix (Fin D) (Fin D) ℂ) (G : Matrix (Fin D) (Fin D) ℂ) (y eta : ℝ)
    (hG : G.IsHermitian) (hX : X.IsHermitian) (hXm : -1 ≤ X) (hX1 : X ≤ 1)
    (hρ : ρ.IsHermitian) (htrρ : Matrix.trace ρ = 1)
    (htrG : Matrix.trace (NormedSpace.exp G) = 1)
    (heta0 : 0 < eta) (heta1 : eta < 1 / 2)
    (hy : y = (Matrix.trace (ρ * X)).re) :
    eta * ((Matrix.trace (NormedSpace.exp G * X)).re - y) ^ 2 ≤
      umegakiPotential ρ G hρ - umegakiPotential ρ (megStep G X y eta) hρ := by
  have h := meg_step_loss_bound hD G X ρ y eta
    (-2 * eta * ((Matrix.trace (NormedSpace.exp G * X)).re - y)) hG hX hXm hX1 hρ htrρ htrG
    heta0 heta1 rfl
  rw [hy] at h
  have hzero : eta / (1 - 2 * eta) * ((Matrix.trace (ρ * X)).re - (Matrix.trace (ρ * X)).re) ^ 2
      = 0 := by rw [sub_self, zero_pow two_ne_zero, mul_zero]
  rw [hzero, sub_zero] at h
  rw [hy]
  exact h

/-- **Telescoped cumulative loss (first display of the proof of Theorem 1, PDF p. 17)**:
in the noiseless case the per-step bounds of Corollary 1 sum to
`η ∑_{t<T} L_t(ρ̂_t) ≤ D(ρ‖ρ̂_1) − D(ρ‖ρ̂_{T+1})`. -/
public theorem megTrajectory_cumulative_loss_le {D : ℕ} (hD : 0 < D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) {G₀ : Matrix (Fin D) (Fin D) ℂ}
    {X : ℕ → Matrix (Fin D) (Fin D) ℂ} {y : ℕ → ℝ} {eta : ℝ}
    (hG₀ : G₀.IsHermitian) (hX : ∀ t, (X t).IsHermitian)
    (hXm : ∀ t, -1 ≤ X t) (hX1 : ∀ t, X t ≤ 1)
    (htr₀ : Matrix.trace (NormedSpace.exp G₀) = 1)
    (hρ : ρ.IsHermitian) (htrρ : Matrix.trace ρ = 1)
    (heta0 : 0 < eta) (heta1 : eta < 1 / 2)
    (hy : ∀ t, y t = (Matrix.trace (ρ * X t)).re) (T : ℕ) :
    eta * ∑ t ∈ Finset.range T,
        ((Matrix.trace (NormedSpace.exp (megTrajectory G₀ X y eta t) * X t)).re - y t) ^ 2 ≤
      umegakiPotential ρ (megTrajectory G₀ X y eta 0) hρ -
        umegakiPotential ρ (megTrajectory G₀ X y eta T) hρ := by
  have hG := megTrajectory_hermitian (y := y) (eta := eta) hG₀ hX
  have htr := megTrajectory_density (y := y) (eta := eta) hD hG₀ hX htr₀
  rw [show megTrajectory G₀ X y eta 0 = G₀ from rfl]
  induction T with
  | zero =>
    simp only [Finset.sum_range_zero, mul_zero]
    rw [show megTrajectory G₀ X y eta 0 = G₀ from rfl, sub_self]
  | succ T ih =>
    have hstep := megCorollary1 hD ρ (X T) (megTrajectory G₀ X y eta T) (y T) eta
      (hG T) (hX T) (hXm T) (hX1 T) hρ htrρ (htr T).2 heta0 heta1 (hy T)
    rw [Finset.sum_range_succ, mul_add,
      show megTrajectory G₀ X y eta (T + 1) = megStep (megTrajectory G₀ X y eta T) (X T) (y T) eta from
        rfl]
    linarith

/-- The potential against a scalar multiple of the identity is `tr(ρ log ρ) − c`. -/
public theorem umegakiPotential_scalar {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ)
    (hρ : ρ.IsHermitian) (htr : Matrix.trace ρ = 1) (c : ℝ) :
    umegakiPotential ρ (c • (1 : Matrix (Fin D) (Fin D) ℂ)) hρ =
      (Matrix.trace (ρ * (HermitianMat.log ⟨ρ, hρ⟩).mat)).re - c := by
  have h2 : (Matrix.trace (ρ * (c • (1 : Matrix (Fin D) (Fin D) ℂ)))).re = c := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
      htr, Complex.one_re, mul_one]
  rw [umegakiPotential_eq, h2]

/-- `log (exp H) = H` for Hermitian `H`. -/
public theorem hermitianMat_log_exp {d : Type*} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) : H.exp.log = H := by
  rw [HermitianMat.log, HermitianMat.exp, ← HermitianMat.cfc_comp_apply]
  have h : (fun x => Real.log (Real.exp x)) = id := by
    funext x
    exact Real.log_exp x
  rw [h, HermitianMat.cfc_id]

/-- **Umegaki relative entropy is nonnegative (Klein)** in the form used here: for a state `ρ`
and a Hermitian logarithm `G` of a state `exp G`, `0 ≤ D(ρ‖e^G) = umegakiPotential ρ G hρ`. -/
public theorem umegakiPotential_nonneg {D : ℕ} (ρ G : Matrix (Fin D) (Fin D) ℂ)
    (hρ : ρ.IsHermitian) (hρpsd : ρ.PosSemidef) (htrρ : Matrix.trace ρ = 1)
    (hG : G.IsHermitian) (htrG : Matrix.trace (NormedSpace.exp G) = 1) :
    0 ≤ umegakiPotential ρ G hρ := by
  let Hρ : HermitianMat (Fin D) ℂ := ⟨ρ, hρ⟩
  let H : HermitianMat (Fin D) ℂ := ⟨G, hG⟩
  have htrR : Hρ.trace = 1 := by
    rw [HermitianMat.trace_eq_re_trace, show Hρ.mat = ρ from rfl, htrρ, RCLike.one_re]
  have htrS : H.exp.trace = 1 := by
    rw [HermitianMat.trace_eq_re_trace, mmw_hermitian_exp_mat H, show H.mat = G from rfl, htrG,
      RCLike.one_re]
  let R : MState (Fin D) := ⟨Hρ, HermitianMat.zero_le_iff.mpr hρpsd, htrR⟩
  let S : MState (Fin D) := ⟨H.exp, H.exp_nonneg, htrS⟩
  have hRM : R.M = Hρ := rfl
  have hSM : S.M = H.exp := rfl
  have hker : S.M.ker ≤ R.M.ker := by
    have h : H.exp.ker = ⊥ := HermitianMat.nonSingular_iff_ker_bot.mp inferInstance
    rw [hSM]
    exact h ▸ bot_le
  have h := inner_log_sub_log_nonneg hker
  rw [HermitianMat.inner_eq_re_trace, hRM, hSM, hermitianMat_log_exp H] at h
  simp only [HermitianMat.mat_sub, Matrix.mul_sub, Matrix.trace_sub, map_sub] at h
  rw [umegakiPotential_eq]
  exact h

/-- **`D(ρ‖ρ̂_1) ≤ log d` for `ρ̂_1 = I/d`**: the von Neumann entropy of a state is
nonnegative, so the initial potential of the maximally mixed estimate is `log d − S(ρ) ≤ log d`. -/
public theorem umegakiPotential_le_log_dim {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ)
    (hρ : ρ.IsHermitian) (hρpsd : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    umegakiPotential ρ (-(Real.log (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℂ)) hρ ≤
      Real.log (D : ℝ) := by
  rw [umegakiPotential_scalar ρ hρ htr]
  let Hρ : HermitianMat (Fin D) ℂ := ⟨ρ, hρ⟩
  have htr' : Hρ.trace = 1 := by
    rw [HermitianMat.trace_eq_re_trace, show Hρ.mat = ρ from rfl, htr, RCLike.one_re]
  let R : MState (Fin D) := ⟨Hρ, HermitianMat.zero_le_iff.mpr hρpsd, htr'⟩
  have hRM : R.M = Hρ := rfl
  have hS := Sᵥₙ_nonneg R
  have hSeq := Sᵥₙ_eq_neg_trace_log R
  rw [HermitianMat.inner_eq_re_trace, hRM] at hSeq
  rw [show Hρ.mat = ρ from rfl, Matrix.trace_mul_comm,
    show Hρ.log = HermitianMat.log ⟨ρ, hρ⟩ from rfl] at hSeq
  rw [show RCLike.re (Matrix.trace (ρ * (HermitianMat.log ⟨ρ, hρ⟩).mat)) =
    (Matrix.trace (ρ * (HermitianMat.log ⟨ρ, hρ⟩).mat)).re from rfl] at hSeq
  linarith

/-- For `c = −log d` the exponential `exp (c • I)` is the maximally mixed state `I/d`. -/
public theorem exp_neg_log_smul_one {D : ℕ} (hD : 0 < D) :
    Matrix.trace (NormedSpace.exp (-(Real.log (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℂ))) = 1 := by
  have h1 : NormedSpace.exp (-(Real.log (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℂ))
      = Real.exp (-(Real.log (D : ℝ))) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    calc
      NormedSpace.exp (-(Real.log (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℂ))
          = NormedSpace.exp ((0 : Matrix (Fin D) (Fin D) ℂ) +
            -(Real.log (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℂ)) := by rw [zero_add]
      _ = Real.exp (-(Real.log (D : ℝ))) • NormedSpace.exp (0 : Matrix (Fin D) (Fin D) ℂ) :=
        mmw_exp_scalar_shift D 0 _
      _ = _ := by rw [NormedSpace.exp_zero]
  have hreal : Real.exp (-(Real.log (D : ℝ))) * (D : ℝ) = 1 := by
    rw [Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hD),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD))]
  rw [h1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, RCLike.real_smul_eq_coe_mul,
    ← RCLike.ofReal_natCast (K := ℂ), ← RCLike.ofReal_mul (K := ℂ), hreal, RCLike.ofReal_one (K := ℂ)]

/-- **Cumulative-loss bound for the maximally mixed initial estimate**: starting from
`ρ̂_1 = I/d`, the noiseless MEG trajectory satisfies `η ∑_{t<T} L_t(ρ̂_t) ≤ log d`. -/
public theorem megTrajectory_cumulative_loss_le_log_dim {D : ℕ} (hD : 0 < D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) {X : ℕ → Matrix (Fin D) (Fin D) ℂ} {y : ℕ → ℝ} {eta : ℝ}
    (hX : ∀ t, (X t).IsHermitian) (hXm : ∀ t, -1 ≤ X t) (hX1 : ∀ t, X t ≤ 1)
    (hρ : ρ.IsHermitian) (hρpsd : ρ.PosSemidef) (htrρ : Matrix.trace ρ = 1)
    (heta0 : 0 < eta) (heta1 : eta < 1 / 2)
    (hy : ∀ t, y t = (Matrix.trace (ρ * X t)).re) (T : ℕ) :
    eta * ∑ t ∈ Finset.range T,
        ((Matrix.trace (NormedSpace.exp (megTrajectory (-(Real.log (D : ℝ)) •
          (1 : Matrix (Fin D) (Fin D) ℂ)) X y eta t) * X t)).re - y t) ^ 2 ≤
      Real.log (D : ℝ) := by
  have hG₀ : (-(Real.log (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℂ)).IsHermitian :=
    (Matrix.isHermitian_one (n := Fin D)).smul (by simp [IsSelfAdjoint])
  have htr₀ := exp_neg_log_smul_one (D := D) hD
  have h := megTrajectory_cumulative_loss_le (X := X) (y := y) (eta := eta) hD ρ hG₀ hX hXm hX1
    htr₀ hρ htrρ heta0 heta1 hy T
  rw [show megTrajectory (-(Real.log (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℂ)) X y eta 0 =
    -(Real.log (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℂ) from rfl] at h
  have hle := umegakiPotential_le_log_dim ρ hρ hρpsd htrρ
  have hG := megTrajectory_hermitian (y := y) (eta := eta) hG₀ hX
  have htr := megTrajectory_density (X := X) (y := y) (eta := eta) hD hG₀ hX htr₀
  have hnn := umegakiPotential_nonneg ρ (megTrajectory _ X y eta T) hρ hρpsd htrρ (hG T)
    (htr T).2
  linarith

end QatlibQuantumMeasurement.Papers.OnlineQST18
