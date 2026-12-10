module

public import QatlibQuantumMeasurement.Papers.NussCher09.CommonSupport
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

open Set Filter
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.NussCher09

universe u
variable {I : Type u} [Fintype I]

private theorem eventual_lower_log (p q : I → ℝ) {M C : ℝ} (hM : 0 < M)
    (h : ∀ (n : ℕ) {a : ℝ}, 0 < a →
      Real.exp (-a) * M ^ n * (1 - (n : ℝ) * C / a ^ 2) ≤ productOverlap p q n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < productOverlap p q n / 2 ∧
      Real.log M - ε < Real.log (productOverlap p q n / 2) / (n : ℝ) := by
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (2 * C / δ ^ 2) (Real.log 4 / δ)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsmall : max 1 (max (2 * C / δ ^ 2) (Real.log 4 / δ)) < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hn)
  have hnReal : 0 < (n : ℝ) := by linarith [(le_max_left (1 : ℝ) _).trans_lt hsmall]
  have hvar : 2 * C < (n : ℝ) * δ ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hδ)).mp ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hsmall))
  have hlog : Real.log 4 < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hsmall))
  let a := (n : ℝ) * δ
  have ha : 0 < a := mul_pos hnReal hδ
  have hhalf : (n : ℝ) * C / a ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
    dsimp [a]
    have hm := mul_lt_mul_of_pos_left hvar hnReal
    nlinarith [hm]
  have hweight : 0 < Real.exp (-a) * M ^ n := mul_pos (Real.exp_pos _) (pow_pos hM _)
  have hc : Real.exp (-a) * M ^ n / 4 ≤ productOverlap p q n / 2 := by
    have hbound := (mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - (n : ℝ) * C / a ^ 2 by linarith)
      hweight.le).trans (h n ha)
    linarith
  have hpos : 0 < productOverlap p q n / 2 := (div_pos hweight (by norm_num)).trans_le hc
  refine ⟨hpos, (lt_div_iff₀ hnReal).mpr ?_⟩
  have hlogbound := Real.log_le_log (div_pos hweight (by norm_num)) hc
  rw [Real.log_div hweight.ne' (by norm_num : (4 : ℝ) ≠ 0),
    Real.log_mul (Real.exp_pos _).ne' (pow_pos hM _).ne', Real.log_exp, Real.log_pow] at hlogbound
  have hδ' : ε = 2 * δ := by dsimp [δ]; ring
  change (Real.log M - ε) * (n : ℝ) < _
  dsimp [a] at hlogbound
  nlinarith [hlogbound, hlog, hδ']

/-- Finite-alphabet Chernoff limit on nonempty common support. It allows zero
probabilities off the common support and either optimal endpoint. -/
theorem finite_chernoff_limit (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hcommon : ∃ i, 0 < p i ∧ 0 < q i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (supportMoment p q) (Icc 0 1) s) :
    Tendsto (fun n : ℕ => Real.log (productOverlap p q n / 2) / (n : ℝ)) atTop
      (𝓝 (Real.log (supportMoment p q s))) := by
  let M := supportMoment p q s
  have hM : 0 < M := supportMoment_pos p q hcommon s
  obtain ⟨C, _, hlow⟩ := exists_productOverlap_lower p q hp hq hcommon hs hmin
  have hε₁ := eventual_lower_log p q hM hlow (by norm_num : (0 : ℝ) < 1)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro lo hlo
    have h := eventual_lower_log p q hM hlow (sub_pos.mpr hlo)
    filter_upwards [h] with n hn
    have e : Real.log M - (Real.log M - lo) = lo := by ring
    exact e ▸ hn.2
  · intro hi hhi
    filter_upwards [hε₁, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn₁)
    have hu := productOverlap_le_supportMoment p q hp hq hs n
    have hc : productOverlap p q n / 2 ≤ M ^ n := by
      change productOverlap p q n ≤ M ^ n at hu
      linarith [hn.1]
    have hh := Real.log_le_log hn.1 hc
    rw [Real.log_pow] at hh
    exact ((div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hh)).trans_lt hhi

/-- Restricted moments are bounded by the corresponding full moments, including the endpoints. -/
theorem supportMoment_le_chernoffMass (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (s : ℝ) : supportMoment p q s ≤ chernoffMass p q s := by
  classical
  let _ : Fintype (CommonSupport p q) := Fintype.ofFinite (CommonSupport p q)
  let f := fun x => p x ^ (1 - s) * q x ^ s
  change (∑ i : CommonSupport p q, f i) ≤ ∑ i, f i
  have h : (Finset.univ : Finset (CommonSupport p q)) =
      (Finset.univ : Finset I).subtype (fun x => 0 < p x ∧ 0 < q x) :=
    (Finset.subtype_eq_univ.mpr fun _ _ => Finset.mem_univ _).symm
  rw [h, Finset.sum_subtype_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
    mul_nonneg (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hq x) _)

/-- The minimum of the continuous common-support moment equals the infimum of
the full moment, even if the full moment jumps at an endpoint. -/
theorem supportMoment_eq_inf (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hm : IsMinOn (supportMoment p q) (Icc 0 1) s) :
    supportMoment p q s = sInf (chernoffMass p q '' Icc 0 1) := by
  have h : IsGLB (chernoffMass p q '' Icc 0 1) (supportMoment p q s) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hm ht).trans (supportMoment_le_chernoffMass p q hp hq t)
    · intro a ha
      let ok := {t : ℝ | a ≤ supportMoment p q t}
      have closed : IsClosed ok := isClosed_le continuous_const (continuous_supportMoment p q)
      have subset : Ioo (0 : ℝ) 1 ⊆ ok := by
        intro t ht
        change a ≤ supportMoment p q t
        rw [show supportMoment p q t = chernoffMass p q t from chernoffMass_on_support p q hp hq ht.1 ht.2]
        exact ha ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      apply closure_minimal subset closed
      rwa [closure_Ioo zero_ne_one]
  exact h.unique (isGLB_csInf ⟨chernoffMass p q s, ⟨s, hs, rfl⟩⟩ ⟨supportMoment p q s, h.1⟩)

/-- The real logarithm divided by the copy count, extended to `⊥` at zero risk. -/
noncomputable def logRiskRate (risk : ℝ) (n : ℕ) : EReal :=
  if 0 < risk then (Real.log risk / (n : ℝ) : ℝ) else ⊥

/-- Logarithmic risk rate is monotone in nonnegative risk. -/
theorem logRiskRate_mono {a b : ℝ} (h : a ≤ b) (n : ℕ) : logRiskRate a n ≤ logRiskRate b n := by
  unfold logRiskRate
  by_cases ha : 0 < a
  · simp only [ha, ha.trans_le h, ite_true, EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right (Real.log_le_log ha h) (Nat.cast_nonneg _)
  · simp [ha]

/-- The finite-alphabet Chernoff limit allows unequal or disjoint supports.
Multiplying the risk by any positive constant preserves its rate. -/
theorem finite_chernoff_extended (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => logRiskRate (k * productOverlap p q n) n) atTop
      (𝓝 (ENNReal.log (ENNReal.ofReal (sInf (chernoffMass p q '' Icc 0 1))))) := by
  obtain ⟨s, hs, hm⟩ := exists_supportMoment_min p q
  rw [← supportMoment_eq_inf p q hp hq hs hm]
  by_cases hcommon : ∃ i, 0 < p i ∧ 0 < q i
  · have hM := supportMoment_pos p q hcommon s
    rw [ENNReal.log_ofReal_of_pos hM]
    have hbase := finite_chernoff_limit p q hp hq hcommon hs hm
    obtain ⟨C, _, hlow⟩ := exists_productOverlap_lower p q hp hq hcommon hs hm
    have hevent : ∀ᶠ n : ℕ in atTop, 0 < productOverlap p q n / 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hvar := hlow n (a := (n : ℝ) * C + 1) (by positivity)
      have hpc : 0 ≤ (n : ℝ) * C := by positivity
      have hsq : (n : ℝ) * C < ((n : ℝ) * C + 1) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) * C)]
      have hδ : 0 < 1 - (n : ℝ) * C / ((n : ℝ) * C + 1) ^ 2 := by
        apply sub_pos.mpr
        exact (div_lt_iff₀ (by positivity)).mpr (by simpa using hsq)
      exact div_pos ((mul_pos (mul_pos (Real.exp_pos _) (pow_pos hM _)) hδ).trans_le hvar) (by norm_num)
    have hcorrection : Tendsto (fun n : ℕ => Real.log (2 * k) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hscaled := EReal.tendsto_coe.mpr (hbase.add hcorrection)
    rw [add_zero] at hscaled
    apply hscaled.congr'
    filter_upwards [hevent] with n hn
    have hpos : 0 < k * productOverlap p q n := mul_pos hk (by linarith)
    rw [logRiskRate, ite_eq_left hpos]
    congr 1
    rw [← add_div, ← Real.log_mul hn.ne' (by positivity : 2 * k ≠ 0)]
    ring_nf
  · have hdisjoint (i) : p i = 0 ∨ q i = 0 := by
      by_cases h₀ : 0 < p i
      · exact Or.inr (le_antisymm (le_of_not_gt fun h₁ => hcommon ⟨i, h₀, h₁⟩) (hq i))
      · exact Or.inl (le_antisymm (le_of_not_gt h₀) (hp i))
    have hempty : IsEmpty (CommonSupport p q) := ⟨fun i => hcommon ⟨i, i.prop⟩⟩
    have hzero : supportMoment p q s = 0 := by
      unfold supportMoment chernoffMass
      simp
    rw [hzero, ENNReal.ofReal_zero, ENNReal.log_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.succ_le_iff.mp hn))
    simp [logRiskRate, productOverlap_eq_zero_of_disjoint p q hp hq hdisjoint m]

end QatlibQuantumMeasurement.Papers.NussCher09
