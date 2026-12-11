module

public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDLaw
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.IIDScore
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.GramScaling
public import QatlibQuantumMeasurement.Papers.LocalSICTomo24.MultivarCR

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMeasurement.Papers.LocalSICTomo24

open Filter Matrix WithLp MeasureTheory
open scoped Topology

/-- Repeated independent draws multiply the Fisher linear map by M.
The corresponding contrast lower bound is divided by M, including when
the Fisher map is singular. -/
theorem iidFisherContrast_eq_div {W J : Type*} [Fintype W] [DecidableEq W]
    [Fintype J] [DecidableEq J] (M : ℕ) (hM : M ≠ 0)
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (hn : ∑ w, p w = 1)
    (score : W → J → ℝ) (hc : ∀ j, ∑ w, p w * score w j = 0) (g : J → ℝ) :
    fisherContrast (iidMass (n := M) p) (iidScore score) g = fisherContrast p score g / M := by
  let single := (weightedScores p score).toEuclideanLin
  let joint := (weightedScores (iidMass (n := M) p) (iidScore score)).toEuclideanLin
  have hmat :
      (fun i j => fisherEntry (iidMass (n := M) p) (iidScore score) i j : Matrix J J ℝ) =
        (M : ℝ) • (fun i j => fisherEntry p score i j : Matrix J J ℝ) := by
    ext i j
    change fisherEntry (iidMass (n := M) p) (iidScore score) i j =
      (M : ℝ) * fisherEntry p score i j
    exact fisherEntry_iid (n := M) p hn score hc i j
  have hGram : gram joint = (M : ℝ) • gram single := by
    dsimp [joint, single]
    rw [← fisherMatrix_gram _ _ (iidMass_nonneg p hp), ← fisherMatrix_gram _ _ hp]
    exact (congrArg Matrix.toEuclideanLin hmat).trans
      (Matrix.toEuclideanLin.map_smul _ _)
  change inner ℝ (toLp 2 g) (gramPseudoInv joint (toLp 2 g)) =
    inner ℝ (toLp 2 g) (gramPseudoInv single (toLp 2 g)) / M
  have hpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  rw [gramPseudoInv_smul_gram hpos hGram, inner_smul_right, div_eq_inv_mul]

/-- The joint probability along an axis is the product of the corresponding
one-shot SIC probabilities along that axis. -/
noncomputable def sicIIDAxisProb {N M : ℕ} {J : Type*} [DecidableEq J]
    (ρ : (J → ℝ) → WordMatrix N) (θ : J → ℝ) (j : J)
    (w : Fin M → (Fin N → Fin 4)) (t : ℝ) : ℝ :=
  iidMass (fun a => sicAxisProb ρ θ j a t) w

set_option maxHeartbeats 800000 in
/-- A locally unbiased contrast of the unknown state based on M independent
SIC words satisfies the one-shot Fisher bound divided by M. -/
theorem sicBornIID_contrastCR {N M : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (hM : M ≠ 0)
    (ρ : (J → ℝ) → WordMatrix N) (θ : J → ℝ)
    (dp : (Fin N → Fin 4) → J → ℝ) (v : (Fin M → (Fin N → Fin 4)) → ℝ)
    (f : (J → ℝ) → ℝ) (g : J → ℝ)
    (hbase : (ρ θ).trace.re ≠ 0) (hp0 : ∀ w, 0 ≤ sicBornWeight (ρ θ) w)
    (htr : ∀ j, ∀ᶠ t in 𝓝 (θ j), (ρ (Function.update θ j t)).trace.re ≠ 0)
    (hp : ∀ j w, ∀ᶠ t in 𝓝 (θ j), 0 ≤ sicAxisProb ρ θ j w t)
    (hd : ∀ j w, HasDerivAt (sicAxisProb ρ θ j w) (dp w j) (θ j))
    (hf : ∀ j, HasDerivAt (fun t => f (Function.update θ j t)) (g j) (θ j))
    (hu : ∀ j, (fun t => ∑ w, v w * sicIIDAxisProb ρ θ j w t) =ᶠ[𝓝 (θ j)]
      fun t => f (Function.update θ j t)) :
    fisherContrast (sicBornWeight (ρ θ)) (sicScores ρ θ dp) g / M ≤
      ∑ w, iidMass (sicBornWeight (ρ θ)) w * (v w - f θ) ^ 2 := by
  let p := sicBornWeight (ρ θ)
  let score := sicScores ρ θ dp
  have hsum : ∑ a, p a = 1 := sum_sicBornWeight _ hbase
  have hn (j : J) : (fun t => ∑ a, sicAxisProb ρ θ j a t) =ᶠ[𝓝 (θ j)] fun _ => 1 :=
    (htr j).mono fun t h => sum_sicBornWeight _ h
  have hc (j : J) : ∑ a, p a * score a j = 0 := by
    simpa [p, score, sicScores, sicAxisProb, Function.update_eq_self] using
      sum_prob_mul_supportScore_eq_zero (sicAxisProb ρ θ j) (fun a => dp a j) (θ j)
        (hd j) (hp j) (hn j)
  rw [← iidFisherContrast_eq_div M hM p hp0 hsum score hc]
  apply weightedFisher_contrast _ _ _ _ (iidMass_nonneg p hp0)
  intro j
  have hprod (w : Fin M → (Fin N → Fin 4)) :
      HasDerivAt (sicIIDAxisProb ρ θ j w) (iidMass p w * iidScore score w j) (θ j) := by
    change HasDerivAt (fun t => ∏ i, sicAxisProb ρ θ j (w i) t) _ _
    simpa only [iidMass, iidScore, sicAxisProb, p, score, sicScores,
      Function.update_eq_self] using
      hasDerivAt_prod_eq_prod_mul_sum_supportScore (fun i t => sicAxisProb ρ θ j (w i) t)
        (fun i => dp (w i) j) (θ j) (fun i => hd j (w i)) (fun i => hp j (w i))
  have hnonneg (w : Fin M → (Fin N → Fin 4)) :
      ∀ᶠ t in 𝓝 (θ j), 0 ≤ sicIIDAxisProb ρ θ j w t :=
    (Filter.eventually_all.mpr (hp j)).mono
      (fun t ht => iidMass_nonneg _ ht w)
  have hjoint :
      (fun t => ∑ w : Fin M → (Fin N → Fin 4), sicIIDAxisProb ρ θ j w t) =ᶠ[𝓝 (θ j)] fun _ => 1 :=
    (hn j).mono fun t h => iidMass_sum _ h
  have heq (w : Fin M → (Fin N → Fin 4)) : sicIIDAxisProb ρ θ j w (θ j) = iidMass p w := by
    simp [sicIIDAxisProb, sicAxisProb, p, Function.update_eq_self]
  have hscore :
      (∑ w, sicIIDAxisProb ρ θ j w (θ j) * (v w - f (Function.update θ j (θ j))) *
        supportScore (sicIIDAxisProb ρ θ j w (θ j)) (iidMass p w * iidScore score w j)) = g j :=
    supportScore_moment (sicIIDAxisProb ρ θ j) (fun w => iidMass p w * iidScore score w j) v
      (fun t => f (Function.update θ j t)) (g j) (θ j) hprod hnonneg hjoint (hu j) (hf j)
  rw [← hscore]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [heq, Function.update_eq_self]
  by_cases h0 : iidMass p w = 0
  · simp [h0]
  · rw [supportScore, mul_div_cancel_left₀ _ h0]

/-- For M actual independent product-SIC shots, the trace-square risk of a
locally unbiased Hermitian estimate satisfies the Cramér–Rao sum of
one-shot pseudoinverse contrast terms divided by M. -/
theorem sicBornIID_traceCR {N M : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (hM : M ≠ 0)
    (ρ : (J → ℝ) → WordMatrix N) (θ : J → ℝ)
    (dp : (Fin N → Fin 4) → J → ℝ) (T : (Fin M → (Fin N → Fin 4)) → WordMatrix N)
    (D : (Fin N → Bool) → (Fin N → Bool) → Bool → J → ℝ)
    (hρ : (ρ θ).IsHermitian) (hT : ∀ w, (T w).IsHermitian)
    (hbase : (ρ θ).trace.re ≠ 0) (hp0 : ∀ w, 0 ≤ sicBornWeight (ρ θ) w)
    (htr : ∀ j, ∀ᶠ t in 𝓝 (θ j), (ρ (Function.update θ j t)).trace.re ≠ 0)
    (hp : ∀ j w, ∀ᶠ t in 𝓝 (θ j), 0 ≤ sicAxisProb ρ θ j w t)
    (hd : ∀ j w, HasDerivAt (sicAxisProb ρ θ j w) (dp w j) (θ j))
    (hD : ∀ a b k j, HasDerivAt
      (fun t => entryPart k (ρ (Function.update θ j t) a b)) (D a b k j) (θ j))
    (hu : ∀ a b k j, (fun t => ∑ w, entryPart k (T w a b) * sicIIDAxisProb ρ θ j w t)
      =ᶠ[𝓝 (θ j)] fun t => entryPart k (ρ (Function.update θ j t) a b)) :
    (∑ a, ∑ b, ∑ k, fisherContrast (sicBornWeight (ρ θ)) (sicScores ρ θ dp) (D a b k)) / M ≤
      ∑ w, (sicBornIIDLaw M (ρ θ) hbase hp0).real {w} *
        (((T w - ρ θ) * (T w - ρ θ)).trace.re) := by
  let q := iidMass (n := M) (sicBornWeight (ρ θ))
  simp_rw [sicBornIIDLaw_singleton, Finset.sum_div]
  have bound : ∀ a b k,
      fisherContrast (sicBornWeight (ρ θ)) (sicScores ρ θ dp) (D a b k) / M ≤
        ∑ w, q w * (entryPart k (T w a b) - entryPart k (ρ θ a b)) ^ 2 :=
    fun a b k => sicBornIID_contrastCR hM ρ θ dp (fun w => entryPart k (T w a b))
      (fun z => entryPart k (ρ z a b)) (D a b k) hbase hp0 htr hp hd (hD a b k) (hu a b k)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun k _ => bound a b k).trans_eq ?_
  calc
    (∑ a, ∑ b, ∑ k, ∑ w, q w * (entryPart k (T w a b) - entryPart k (ρ θ a b)) ^ 2) =
        ∑ w, ∑ a, ∑ b, ∑ k, q w * (entryPart k (T w a b) - entryPart k (ρ θ a b)) ^ 2 := by
      conv_lhs =>
        enter [2, a, 2, b]
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, a]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ w, q w * (((T w - ρ θ) * (T w - ρ θ)).trace.re) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [trace_hermitian_sq _ ((hT w).sub hρ)]
      change _ = q w * (∑ a, ∑ b, Complex.normSq (T w a b - ρ θ a b))
      simp_rw [← sum_entryPart_sq, Finset.mul_sum]

end QatlibQuantumMeasurement.Papers.LocalSICTomo24
