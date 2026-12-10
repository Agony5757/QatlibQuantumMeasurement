module

public import QatlibQuantumMeasurement.Papers.NussCher09.OptimalTilt

@[expose] public section

open Set Filter
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.NussCher09

universe u
variable {I J : Type u}

/-- The outcomes with strictly positive mass under both hypotheses. -/
abbrev CommonSupport (p q : I → ℝ) := {i : I // 0 < p i ∧ 0 < q i}

private def mapCopy (f : J → I) : (n : ℕ) → CopyIndex.{u,u} J n → CopyIndex.{u,u} I n
  | 0, _ => PUnit.unit
  | n + 1, x => (f x.1, mapCopy f n x.2)

private theorem mapCopy_injective {f : J → I} (h : Function.Injective f) (n : ℕ) :
    Function.Injective (mapCopy f n) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim a b
  | succ n ih =>
      intro a b hab
      change (f a.1, mapCopy f n a.2) = (f b.1, mapCopy f n b.2) at hab
      exact Prod.ext (h (congrArg Prod.fst hab)) (ih (congrArg Prod.snd hab))

private theorem copyWeight_map (p : I → ℝ) (f : J → I) (n : ℕ) (x : CopyIndex.{u,u} J n) :
    copyWeight p n (mapCopy f n x) = copyWeight (p ∘ f) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change p (f x.1) * copyWeight p n (mapCopy f n x.2) =
        p (f x.1) * copyWeight (p ∘ f) n x.2
      rw [ih]

/-- Restricting both weights to a subset of outcomes cannot increase their
product overlap. The common positive support can therefore be used for the
lower bound even when some one-copy probabilities are zero. -/
theorem productOverlap_mono_embed [Fintype I] [Fintype J] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (f : J ↪ I) (n : ℕ) :
    productOverlap (p ∘ f) (q ∘ f) n ≤ productOverlap p q n := by
  let e : CopyIndex.{u,u} J n ↪ CopyIndex.{u,u} I n := ⟨mapCopy f n, mapCopy_injective f.injective n⟩
  let weight := fun x : CopyIndex.{u,u} I n => min (copyWeight p n x) (copyWeight q n x)
  change (∑ x : CopyIndex.{u,u} J n, min (copyWeight (p ∘ f) n x) (copyWeight (q ∘ f) n x)) ≤
    ∑ x : CopyIndex.{u,u} I n, weight x
  calc
    _ = ∑ x ∈ (Finset.univ.map e), weight x := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x _
      change _ = min (copyWeight p n (mapCopy f n x)) (copyWeight q n (mapCopy f n x))
      rw [copyWeight_map, copyWeight_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      le_min (copyWeight_nonneg hp n x) (copyWeight_nonneg hq n x)

/-- The full and common-support Chernoff moments coincide at every interior
parameter even when either input law vanishes on part of the alphabet. -/
theorem chernoffMass_on_support [Fintype I] (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    let J := CommonSupport p q
    let _ : Fintype J := Fintype.ofFinite J
    chernoffMass (fun i : J => p i) (fun i : J => q i) s = chernoffMass p q s := by
  classical
  let _ : Fintype (CommonSupport p q) := Fintype.ofFinite (CommonSupport p q)
  let f := fun x => p x ^ (1 - s) * q x ^ s
  change (∑ i : CommonSupport p q, f i) = ∑ i, f i
  have h : (Finset.univ : Finset (CommonSupport p q)) =
      (Finset.univ : Finset I).subtype (fun x => 0 < p x ∧ 0 < q x) :=
    (Finset.subtype_eq_univ.mpr fun _ _ => Finset.mem_univ _).symm
  rw [h, Finset.sum_subtype_eq_sum_filter]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hnot
  have hc : ¬ (0 < p x ∧ 0 < q x) := fun h => hnot (Finset.mem_filter.mpr ⟨hx,h⟩)
  dsimp only [f]
  by_cases h₀ : 0 < p x
  · have h₁ : q x = 0 := le_antisymm (le_of_not_gt (fun h => hc ⟨h₀,h⟩)) (hq x)
    rw [h₁, Real.zero_rpow hs₀.ne', mul_zero]
  · have h₁ : p x = 0 := le_antisymm (le_of_not_gt h₀) (hp x)
    rw [h₁, Real.zero_rpow (sub_pos.mpr hs₁).ne', zero_mul]

/-- Restricting to the common positive support gives a continuous moment whose
closed-interval endpoint values are the one-sided limits of the full moment. -/
noncomputable def supportMoment [Fintype I] (p q : I → ℝ) (s : ℝ) : ℝ :=
  let _ : Fintype (CommonSupport p q) := Fintype.ofFinite (CommonSupport p q)
  chernoffMass (fun i : CommonSupport p q => p i) (fun i : CommonSupport p q => q i) s

/-- The common-support Chernoff moment is continuous, including the endpoints. -/
theorem continuous_supportMoment [Fintype I] (p q : I → ℝ) : Continuous (supportMoment p q) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (@hasDerivAt_chernoffMass (CommonSupport p q) (Fintype.ofFinite _)
    (fun i => p i) (fun i => q i) (fun i => i.prop.1) (fun i => i.prop.2) s).continuousAt

/-- The full product overlap is bounded by the common-support moment to the
power of the copy count for every parameter in the closed interval. -/
theorem productOverlap_le_supportMoment [Fintype I] (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    productOverlap p q n ≤ supportMoment p q s ^ n := by
  let ok := {t : ℝ | productOverlap p q n ≤ supportMoment p q t ^ n}
  have closed : IsClosed ok := isClosed_le continuous_const ((continuous_supportMoment p q).pow n)
  have interior : Ioo (0 : ℝ) 1 ⊆ ok := by
    intro t ht
    change productOverlap p q n ≤ supportMoment p q t ^ n
    have ht' : supportMoment p q t = ∑ i, p i ^ (1 - t) * q i ^ t :=
      chernoffMass_on_support p q hp hq ht.1 ht.2
    rw [ht']
    exact productOverlap_le_chernoff p q hp hq ht.1.le ht.2.le n
  have hclosure : s ∈ closure (Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo zero_ne_one]
  exact closure_minimal interior closed hclosure

/-- The common-support moment attains a minimum, even for unequal supports. -/
theorem exists_supportMoment_min [Fintype I] (p q : I → ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1, IsMinOn (supportMoment p q) (Icc 0 1) s :=
  isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ (continuous_supportMoment p q).continuousOn

variable [Fintype I]

/-- If the laws have a common positive outcome, the moment restricted to the
common support stays positive on the closed tilt interval. -/
theorem supportMoment_pos (p q : I → ℝ) (h : ∃ i, 0 < p i ∧ 0 < q i) (s : ℝ) :
    0 < supportMoment p q s := by
  classical
  obtain ⟨i, hi⟩ := h
  let J := CommonSupport p q
  let inst : Fintype J := Fintype.ofFinite J
  change 0 < ∑ j ∈ @Finset.univ J inst, p j ^ (1 - s) * q j ^ s
  apply Finset.sum_pos
  · intro j _
    exact mul_pos (Real.rpow_pos_of_pos j.prop.1 _) (Real.rpow_pos_of_pos j.prop.2 _)
  · exact ⟨⟨i, hi⟩, by simp⟩

/-- Positive common support yields an explicit finite risk lower bound at the
optimal tilt. The constant is the one-copy variance under that tilt. -/
theorem exists_productOverlap_lower (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hcommon : ∃ i, 0 < p i ∧ 0 < q i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (supportMoment p q) (Icc 0 1) s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {a : ℝ}, 0 < a →
      Real.exp (-a) * supportMoment p q s ^ n * (1 - (n : ℝ) * C / a ^ 2) ≤ productOverlap p q n := by
  classical
  let J := CommonSupport p q
  let _ : Fintype J := Fintype.ofFinite J
  let f : J ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let p' := p ∘ f
  let q' := q ∘ f
  let l := fun i : J => Real.log (q' i) - Real.log (p' i)
  let M := supportMoment p q s
  let t := fun i => p' i ^ (1 - s) * q' i ^ s
  let r := fun i => t i / M
  let m := ∑ i, r i * l i
  let C := ∑ i, r i * (l i - m) ^ 2
  have hM : 0 < M := supportMoment_pos p q hcommon s
  have ht : (∑ i : J, t i) = M := rfl
  have hp' (i : J) : 0 < p' i := i.prop.1
  have hq' (i : J) : 0 < q' i := i.prop.2
  have hr (i) : 0 ≤ r i :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hp' i).le _) (Real.rpow_nonneg (hq' i).le _)) hM.le
  have hmass : ∑ i, r i = 1 := by
    dsimp only [r]
    rw [← Finset.sum_div, ht, div_self hM.ne']
  have hv (i : J) : M * r i = t i := by
    change M * (t i / M) = t i
    rw [mul_comm, div_mul_cancel₀ _ hM.ne']
  have hm : m = (∑ i : J, t i * l i) / M := by
    simp only [m, r, ← Finset.sum_div, div_mul_eq_mul_div]
  have signs : s * m ≤ 0 ∧ -(1 - s) * m ≤ 0 := by
    rw [hm]
    exact optimal_tilt_signs p' q' hp' hq' hs hmin hM
  refine ⟨C, Finset.sum_nonneg (fun x _ => mul_nonneg (hr x) (sq_nonneg _)), ?_⟩
  intro n a ha
  have hlow := productOverlap_ge_tilted p' q' r hp' hq' hr hmass hs.1 hs.2 hM.le ha hv n signs.1 signs.2
  exact hlow.trans (productOverlap_mono_embed p q hp hq f n)

end QatlibQuantumMeasurement.Papers.NussCher09
