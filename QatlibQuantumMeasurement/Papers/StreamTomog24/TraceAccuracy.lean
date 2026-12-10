module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Convert the conditional second-moment estimate and explicit failure flag
of streaming tomography into the trace-accuracy guarantee. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.StreamTomog24

/-- The sample and discretization choices in the proof after Eq. (130)
make the conditional trace-norm second moment at most ε²/24. -/
theorem trace_second_moment_bound_at_source_parameters {d r n ε : ℝ}
    (hr : 1 ≤ r) (hn : 0 < n) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hsample : 900*d*r/ε^2 ≤ n) :
    let η := ε^2/(1200*r)
    8*r*(d+η*n)/((1-η)*n) ≤ ε^2/24 := by
  dsimp only
  let η := ε^2/(1200*r)
  have hr₀ : 0 < r := by linarith
  have hε₂ : ε^2 ≤ 1 := by
    simpa using (sq_le_sq₀ hε.le (by norm_num : (0:ℝ) ≤ 1)).mpr hε₁
  have hη : η ≤ 1/1200 := by
    apply (div_le_iff₀ (show 0 < 1200*r by positivity)).2
    linarith only [hε₂, hr]
  have hden : 0 < 1-η := by linarith only [hη]
  have hsample' := (div_le_iff₀ (sq_pos_of_pos hε)).mp hsample
  have hdr : d*r/n ≤ ε^2/900 := by
    apply (div_le_iff₀ hn).2
    nlinarith only [hsample']
  have hBias : r*η = ε^2/1200 := by dsimp [η]; field_simp
  have hnum : d*r/n+r*η ≤ ε^2*(1/900+1/1200) := by rw [hBias]; linarith only [hdr]
  change 8*r*(d+η*n)/((1-η)*n) ≤ _
  calc
    _ = (8/(1-η))*(d*r/n+r*η) := by field_simp
    _ ≤ (8/(1-η))*(ε^2*(1/900+1/1200)) := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ ≤ 16*(ε^2*(1/900+1/1200)) := by
      refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).2 ?_) (by positivity)
      linarith only [hη]
    _ ≤ _ := by nlinarith only [sq_nonneg ε]

/-- The second-moment estimate and a separate failure flag imply at least
15/16 success for the source's explicit trace-accuracy parameter choice. -/
theorem finite_trace_accuracy_of_second_moment {Ω : Type*} [Fintype Ω]
    (p : Option Ω → ℝ) (hNonneg : ∀ w, 0 ≤ p w) (hMass : ∑ w, p w = 1) (cost : Ω → ℝ)
    {d r n ε : ℝ} (hr : 1 ≤ r) (hn : 0 < n) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hsample : 900*d*r/ε^2 ≤ n)
    (hFail : let η := ε^2/(1200*r); p none ≤ 2*η/(1+η))
    (hMoment : let η := ε^2/(1200*r)
      (∑ w, p (some w) * (cost w)^2) ≤
        (∑ w, p (some w)) * (8*r*(d+η*n)/((1-η)*n))) :
    p none + (∑ w, if ε < cost w then p (some w) else 0) ≤ 1/16 := by
  classical
  let η := ε^2/(1200*r)
  have hr₀ : 0 < r := by linarith
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hη : η ≤ 1/1200 := by
    have hε₂ : ε^2 ≤ 1 := by
      simpa using (sq_le_sq₀ hε.le (by norm_num : (0:ℝ) ≤ 1)).mpr hε₁
    exact (div_le_iff₀ (show 0 < 1200*r by positivity)).2 (by linarith only [hε₂, hr])
  have hFlag : p none ≤ 1/600 := by
    calc
      _ ≤ 2*η/(1+η) := hFail
      _ ≤ 2*η := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [sq_nonneg η]
      _ ≤ _ := by linarith only [hη]
  rw [Fintype.sum_option] at hMass
  have hS : (∑ w, p (some w)) ≤ 1 := by linarith only [hMass, hNonneg none]
  have hS₀ : (0:ℝ) ≤ ∑ w, p (some w) := Finset.sum_nonneg fun w _ => hNonneg _
  have hRaw : (∑ w, p (some w) * (cost w)^2) ≤ ε^2/24 :=
    hMoment.trans ((mul_le_mul_of_nonneg_left
      (trace_second_moment_bound_at_source_parameters hr hn hε hε₁ hsample) hS₀).trans
        (mul_le_of_le_one_left (by positivity) hS))
  have hBad : (∑ w, if ε < cost w then p (some w) else 0) ≤ 1/24 := by
    have hWeighted :
        (∑ w, if ε < cost w then p (some w) else 0) * ε^2 ≤
          ∑ w, p (some w) * (cost w)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro w _
      split_ifs with hw
      · exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hε.le (hε.trans hw).le).mpr hw.le) (hNonneg _)
      · rw [zero_mul]
        exact mul_nonneg (hNonneg _) (sq_nonneg _)
    have hsq : 0 < ε^2 := by positivity
    apply (mul_le_mul_iff_right₀ hsq).1
    linarith only [hWeighted.trans hRaw]
  linarith only [hFlag,hBad]

end QatlibQuantumMeasurement.Papers.StreamTomog24
