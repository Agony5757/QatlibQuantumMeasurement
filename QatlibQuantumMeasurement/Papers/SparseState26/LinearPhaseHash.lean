module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Uniform binary matrices for sparse-state phase hashing

In Lemma 2.3 of arXiv:2609.12219v1 the hash is the product of a uniformly
chosen binary matrix and an input bitstring. The rows are sampled from the
whole binary matrix space, including matrices of deficient rank. -/

@[expose] public section

open scoped Matrix

namespace QatlibQuantumMeasurement.Papers.SparseState26

/-- Binary coordinate vectors in the computational basis. -/
public abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- The ensemble of all binary matrices with the indicated output and input lengths. -/
public abbrev HashMatrix (n l : ℕ) := Matrix (Fin l) (Fin n) (ZMod 2)

/-- The actual linear hash in Lemma 2.3. -/
public def hashValue {n l : ℕ} (A : HashMatrix n l) (x : Bits n) : Bits l :=
  A *ᵥ x

/-- The event's elements in the finite sample space. -/
public noncomputable def eventFinset {α : Type*} [Fintype α] (P : α → Prop) : Finset α :=
  @Finset.filter α P (fun a => Classical.propDecidable (P a)) Finset.univ

/-- Counting probability on a finite uniform space. -/
public noncomputable def uniformProbability {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
  ((eventFinset P).card : ℝ) / (Fintype.card α : ℝ)

private theorem uniform_fiber {α β : Type*} [Fintype α] [Fintype β]
    [AddCommGroup α] [AddCommGroup β] (f : α →+ β) (hf : Function.Surjective f) (b : β) :
    uniformProbability (fun a => f a = b) = 1 / (Fintype.card β : ℝ) := by
  classical
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  let K := {a : α // f a = 0}
  let ef : {a : α // f a = b} ≃ K :=
    { toFun := fun a => ⟨a.val - s b, by simp [map_sub, a.property, hs b]⟩
      invFun := fun a => ⟨a.val + s b, by simp [map_add, a.property, hs b]⟩
      left_inv := fun a => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun a => Subtype.ext (add_sub_cancel_right _ _) }
  let ep : α ≃ K × β :=
    { toFun := fun a => (⟨a - s (f a), by simp [map_sub, hs (f a)]⟩, f a)
      invFun := fun y => y.1.val + s y.2
      left_inv := fun a => sub_add_cancel _ _
      right_inv := by
        rintro ⟨a, y⟩
        have h : f (a.val + s y) = y := by simp [map_add, a.property, hs y]
        apply Prod.ext
        · exact Subtype.ext (by simp only [h, add_sub_cancel_right])
        · exact h }
  have hc : Fintype.card α = Fintype.card K * Fintype.card β := by
    rw [Fintype.card_congr ep, Fintype.card_prod]
  have hK : (Fintype.card K : ℝ) ≠ 0 := by
    let : Nonempty K := ⟨⟨0, map_zero f⟩⟩
    exact_mod_cast (Fintype.card_pos (α := K)).ne'
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := β)).ne'
  rw [uniformProbability, eventFinset, ← Fintype.card_subtype, Fintype.card_congr ef, hc, Nat.cast_mul]
  field_simp [hK, hβ]

private theorem binary_eq_one {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private theorem nonzero_bit {n : ℕ} {v : Bits n} (hv : v ≠ 0) : ∃ i, v i = 1 := by
  by_contra hn
  apply hv
  funext i
  by_contra hi
  exact (not_exists.mp hn i) (binary_eq_one hi)

private theorem solve_pair_row {n : ℕ} {d e : Bits n}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (a b : ZMod 2) :
    ∃ r : Bits n, r ⬝ᵥ d = a ∧ r ⬝ᵥ e = b := by
  obtain ⟨i, hi⟩ := nonzero_bit hd
  let r : Bits n := Pi.single i 1
  have hrd : r ⬝ᵥ d = 1 := (single_one_dotProduct i d).trans hi
  have hre : r ⬝ᵥ e = e i := single_one_dotProduct i e
  have hj : ∃ j, e j - d j * e i = 1 := by
    by_cases hz : e i = 0
    · obtain ⟨j, hj⟩ := nonzero_bit he
      exact ⟨j, by simp [hz, hj]⟩
    · have h1 : e i = 1 := binary_eq_one hz
      have hex : ∃ j, e j ≠ d j := by
        by_contra hh
        apply hde
        funext j
        exact (not_ne_iff.mp (not_exists.mp hh j)).symm
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, by rw [h1, mul_one]; exact binary_eq_one (sub_ne_zero.mpr hj)⟩
  obtain ⟨j, hj⟩ := hj
  let t : Bits n := Pi.single j 1 - d j • r
  have htd : t ⬝ᵥ d = 0 := by
    rw [sub_dotProduct, single_one_dotProduct, smul_dotProduct, smul_eq_mul, hrd, mul_one, sub_self]
  have hte : t ⬝ᵥ e = 1 := by
    rw [sub_dotProduct, single_one_dotProduct, smul_dotProduct, smul_eq_mul, hre, hj]
  refine ⟨a • (r - e i • t) + b • t, ?_, ?_⟩
  · simp [add_dotProduct, sub_dotProduct, smul_dotProduct, hrd, htd]
  · simp [add_dotProduct, sub_dotProduct, smul_dotProduct, hre, hte]

private def hashEvaluation {n l : ℕ} (x : Bits n) : HashMatrix n l →+ Bits l where
  toFun A := hashValue A x
  map_zero' := Matrix.zero_mulVec x
  map_add' A B := Matrix.add_mulVec A B x

private theorem hashEvaluation_surjective {n l : ℕ} (x : Bits n) (hx : x ≠ 0) :
    Function.Surjective (hashEvaluation (l := l) x) := by
  obtain ⟨j, hj⟩ := nonzero_bit hx
  intro y
  refine ⟨fun i => y i • Pi.single j 1, ?_⟩
  funext i
  change (y i • Pi.single j 1) ⬝ᵥ x = y i
  rw [smul_dotProduct, single_one_dotProduct, hj, smul_eq_mul, mul_one]

private theorem hashEvaluation_pair_surjective {n l : ℕ} (d e : Bits n)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) :
    Function.Surjective ((hashEvaluation (l := l) d).prod (hashEvaluation (l := l) e)) := by
  rintro ⟨a, b⟩
  choose rows hrows using fun i : Fin l => solve_pair_row hd he hde (a i) (b i)
  refine ⟨rows, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · exact (hrows i).1
  · exact (hrows i).2

private theorem bits_card (l : ℕ) : Fintype.card (Bits l) = 2 ^ l := by
  simp [Bits, ZMod.card]

/-- A fixed nonzero difference has a uniform hash value over all binary matrices. -/
public theorem hash_value_uniform {n l : ℕ} (d : Bits n) (hd : d ≠ 0) (y : Bits l) :
    uniformProbability (fun A : HashMatrix n l => hashValue A d = y) = 1 / (2 : ℝ) ^ l := by
  change uniformProbability (fun A => hashEvaluation d A = y) = _
  simpa only [bits_card, Nat.cast_pow, Nat.cast_ofNat] using
    uniform_fiber (hashEvaluation d) (hashEvaluation_surjective d hd) y

/-- Two distinct nonzero differences over F₂ have independent uniform
hash values for the same random binary matrix. -/
public theorem hash_pair_uniform {n l : ℕ} (d e : Bits n)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (y z : Bits l) :
    uniformProbability (fun A : HashMatrix n l => hashValue A d = y ∧ hashValue A e = z) =
      (1 / (2 : ℝ) ^ l) ^ 2 := by
  have h := uniform_fiber ((hashEvaluation d).prod (hashEvaluation e))
    (hashEvaluation_pair_surjective d e hd he hde) (y, z)
  simp only [Fintype.card_prod, bits_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [div_pow, one_pow, pow_two, ← h]
  congr 1
  funext A
  change (hashValue A d = y ∧ hashValue A e = z) =
    ((hashValue A d, hashValue A e) = (y, z))
  exact propext ⟨fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂,
    fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- Eq. (4): any two distinct inputs collide with probability `1/2ˡ`. -/
public theorem collision_probability {n l : ℕ} (u v : Bits n) (huv : u ≠ v) :
    uniformProbability (fun A : HashMatrix n l => hashValue A v = hashValue A u) =
      1 / (2 : ℝ) ^ l := by
  simpa only [hashValue, Matrix.mulVec_sub, sub_eq_zero] using
    hash_value_uniform (v - u) (sub_ne_zero.mpr (Ne.symm huv)) (0 : Bits l)

/-- The exact joint collision probability used for the conditional
third-element bound in Eq. (5). -/
public theorem joint_collision_probability {n l : ℕ} (u v s : Bits n)
    (huv : u ≠ v) (hus : u ≠ s) (hvs : v ≠ s) :
    uniformProbability (fun A : HashMatrix n l =>
      hashValue A v = hashValue A u ∧ hashValue A s = hashValue A u) =
      (1 / (2 : ℝ) ^ l) ^ 2 := by
  have hzeroV : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have hzeroS : s - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hus)
  have hdiff : v - u ≠ s - u := fun h => hvs (sub_left_inj.mp h)
  simpa only [hashValue, Matrix.mulVec_sub, sub_eq_zero] using
    hash_pair_uniform (v - u) (s - u) hzeroV hzeroS hdiff (0 : Bits l) 0

/-- Conditioning on one collision leaves the third distinct input's
collision probability equal to `1/2ˡ`. -/
public theorem third_collision_given_collision {n l : ℕ} (u v s : Bits n)
    (huv : u ≠ v) (hus : u ≠ s) (hvs : v ≠ s) :
    uniformProbability (fun A : HashMatrix n l =>
      hashValue A v = hashValue A u ∧ hashValue A s = hashValue A u) /
      uniformProbability (fun A : HashMatrix n l => hashValue A v = hashValue A u) =
        1 / (2 : ℝ) ^ l := by
  rw [joint_collision_probability (l := l) u v s huv hus hvs, collision_probability u v huv, pow_two]
  exact mul_div_cancel_right₀ _ (one_div_ne_zero (pow_ne_zero _ (by norm_num)))

private theorem uniform_union_le {α β : Type*} [Fintype α] (T : Finset β)
    (E : β → α → Prop) :
    uniformProbability (fun a => ∃ j ∈ T, E j a) ≤ ∑ j ∈ T, uniformProbability (E j) := by
  classical
  let f : β → Finset α := fun j => eventFinset (E j)
  have hF : eventFinset (fun a => ∃ j ∈ T, E j a) = T.biUnion f := by
    ext a
    simp [f, eventFinset]
  simp only [uniformProbability, hF, div_eq_mul_inv, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← Nat.cast_sum]
  exact_mod_cast (Finset.card_biUnion_le (s := T) (t := f))

private theorem uniform_split {α : Type*} [Fintype α] (P Q : α → Prop) :
    uniformProbability (fun a => P a ∧ Q a) +
      uniformProbability (fun a => P a ∧ ¬Q a) = uniformProbability P := by
  classical
  let s := eventFinset (fun a => P a ∧ Q a)
  let t := eventFinset (fun a => P a ∧ ¬ Q a)
  have hU : s ∪ t = eventFinset P := by
    ext a
    by_cases h : Q a <;> simp [s, t, eventFinset, h]
  have hdisj : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have ha' : P a ∧ Q a := by simpa [s, eventFinset] using ha
    have hb' : P a ∧ ¬ Q a := by simpa [t, eventFinset] using hb
    exact hb'.2 ha'.2
  have h := Finset.card_union_of_disjoint hdisj
  rw [hU] at h
  change (s.card : ℝ) / (Fintype.card α : ℝ) + (t.card : ℝ) / _ = _
  rw [← add_div, ← Nat.cast_add, ← h]
  rfl

/-- A hash isolates the unordered pair in the support when the two inputs
share a bucket with no other support element, as in Definition 2.2. -/
public def IsolatedPair {n l : ℕ} (S : Finset (Bits n)) (A : HashMatrix n l) (u v : Bits n) : Prop :=
  hashValue A v = hashValue A u ∧
    ¬ ∃ s ∈ (S.erase u).erase v, hashValue A s = hashValue A u

/-- For two distinct support elements, isolation is equivalent to the
postselected support fiber consisting of exactly that pair. -/
public theorem isolated_pair_fiber {n l : ℕ} (S : Finset (Bits n)) (A : HashMatrix n l)
    (u v : Bits n) (hu : u ∈ S) (hv : v ∈ S) :
    IsolatedPair S A u v ↔ S.filter (fun s => hashValue A s = hashValue A u) = {u, v} := by
  classical
  unfold IsolatedPair
  constructor
  · rintro ⟨hcol, hex⟩
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, h⟩
      by_cases hsu : s = u
      · exact Or.inl hsu
      · by_cases hsv : s = v
        · exact Or.inr hsv
        · exact (hex ⟨s, Finset.mem_erase.mpr ⟨hsv, Finset.mem_erase.mpr ⟨hsu, hs⟩⟩, h⟩).elim
    · rintro (rfl | rfl)
      · exact ⟨hu, rfl⟩
      · exact ⟨hv, hcol⟩
  · intro h
    constructor
    · have hv' : v ∈ S.filter (fun s => hashValue A s = hashValue A u) := by rw [h]; simp
      exact (Finset.mem_filter.mp hv').2
    · rintro ⟨s, hs, hcol⟩
      obtain ⟨hsv, hs'⟩ := Finset.mem_erase.mp hs
      obtain ⟨hsu, hsS⟩ := Finset.mem_erase.mp hs'
      have hmem : s ∈ S.filter (fun q => hashValue A q = hashValue A u) :=
        Finset.mem_filter.mpr ⟨hsS, hcol⟩
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim hsu hsv

private theorem third_collision_union_le {n l : ℕ} (S : Finset (Bits n)) (u v : Bits n)
    (huv : u ≠ v) :
    uniformProbability (fun A : HashMatrix n l => hashValue A v = hashValue A u ∧
      ∃ s ∈ (S.erase u).erase v, hashValue A s = hashValue A u) ≤
      (((S.erase u).erase v).card : ℝ) * (1 / (2 : ℝ) ^ l) ^ 2 := by
  let T := (S.erase u).erase v
  have hrewrite : (fun A : HashMatrix n l => hashValue A v = hashValue A u ∧
      ∃ s ∈ T, hashValue A s = hashValue A u) =
      fun A => ∃ s ∈ T, hashValue A v = hashValue A u ∧ hashValue A s = hashValue A u := by
    funext A
    exact propext ⟨fun ⟨h, s, hs, hcol⟩ => ⟨s, hs, h, hcol⟩,
      fun ⟨s, hs, h, hcol⟩ => ⟨h, s, hs, hcol⟩⟩
  change uniformProbability (fun A : HashMatrix n l => hashValue A v = hashValue A u ∧
      ∃ s ∈ T, hashValue A s = hashValue A u) ≤ (T.card : ℝ) * (1 / (2 : ℝ) ^ l) ^ 2
  rw [hrewrite]
  refine (uniform_union_le T _).trans_eq ?_
  calc
    _ = ∑ _s ∈ T, (1 / (2 : ℝ) ^ l) ^ 2 := by
      apply Finset.sum_congr rfl
      intro s hs
      have hvs : v ≠ s := Ne.symm (Finset.mem_erase.mp hs).1
      have hus : u ≠ s := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      exact joint_collision_probability u v s huv hus hvs
    _ = _ := by simp

/-- Eq. (5): conditional on the pair collision, the chance that a third
support element also collides is bounded by the number of other elements
divided by the image-space size. -/
public theorem third_collision_union_bound {n l : ℕ} (S : Finset (Bits n)) (u v : Bits n)
    (huv : u ≠ v) :
    uniformProbability (fun A : HashMatrix n l => hashValue A v = hashValue A u ∧
      ∃ s ∈ (S.erase u).erase v, hashValue A s = hashValue A u) /
      uniformProbability (fun A : HashMatrix n l => hashValue A v = hashValue A u) ≤
        (((S.erase u).erase v).card : ℝ) / (2 : ℝ) ^ l := by
  rw [collision_probability u v huv, div_le_iff₀ (by positivity)]
  refine (third_collision_union_le S u v huv).trans_eq ?_
  ring

/-- Eq. (6): with at least twice as many possible hash values as support
points, the probability of observing an isolated pair is at least `1/(2R)`. -/
public theorem isolated_pair_probability_lower {n l : ℕ} (S : Finset (Bits n)) (u v : Bits n)
    (huv : u ≠ v) (hsize : 2 * S.card ≤ 2 ^ l) :
    1 / (2 * (2 : ℝ) ^ l) ≤ uniformProbability (fun A : HashMatrix n l => IsolatedPair S A u v) := by
  let R : ℝ := (2 : ℝ) ^ l
  let T := (S.erase u).erase v
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : (T.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_mono ((Finset.erase_subset v _).trans (Finset.erase_subset u S))
  have hsizeR : 2 * (S.card : ℝ) ≤ R := by
    dsimp [R]
    exact_mod_cast hsize
  have hhalf : (T.card : ℝ) ≤ R / 2 := by linarith
  have hsplit := uniform_split (fun A : HashMatrix n l => hashValue A v = hashValue A u)
    (fun A => ∃ s ∈ T, hashValue A s = hashValue A u)
  change _ + uniformProbability (fun A : HashMatrix n l => IsolatedPair S A u v) = _ at hsplit
  rw [collision_probability u v huv] at hsplit
  have hbad := third_collision_union_le (l := l) S u v huv
  change 1 / (2 * R) ≤ _
  calc
    _ = 1 / R - (R / 2) * (1 / R) ^ 2 := by field_simp [hR.ne']; ring
    _ ≤ 1 / R - (T.card : ℝ) * (1 / R) ^ 2 :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)) _
    _ ≤ _ := by
      dsimp [R, T]
      linarith

/-- For the paper's hash width range, Eq. (6) gives a strict `1/(8k)`
lower bound for each pair's isolated bucket. -/
public theorem isolated_pair_probability_at_width {n l : ℕ} (S : Finset (Bits n)) (u v : Bits n)
    (huv : u ≠ v) (hlo : 2 * S.card ≤ 2 ^ l) (hhi : 2 ^ l < 4 * S.card) :
    1 / (8 * (S.card : ℝ)) < uniformProbability (fun A : HashMatrix n l => IsolatedPair S A u v) := by
  have h : (2 : ℝ) ^ l < 4 * (S.card : ℝ) := by exact_mod_cast hhi
  have hden : 2 * (2 : ℝ) ^ l < 8 * (S.card : ℝ) := by linarith
  exact (one_div_lt_one_div_of_lt (by positivity) hden).trans_le
    (isolated_pair_probability_lower S u v huv hlo)

/-- The reversible register action of Algorithm 1, line 10. Binary addition
in the second register is bitwise XOR. -/
public def hashOracle {n l : ℕ} (A : HashMatrix n l) :
    Bits n × Bits l ≃ Bits n × Bits l where
  toFun q := (q.1, q.2 + hashValue A q.1)
  invFun q := (q.1, q.2 - hashValue A q.1)
  left_inv q := Prod.ext rfl (add_sub_cancel_right q.2 (hashValue A q.1))
  right_inv q := Prod.ext rfl (sub_add_cancel q.2 (hashValue A q.1))

/-- The tagged ket after applying the oracle to the input and a zero ancilla. -/
public def taggedAmplitude {n l : ℕ} (A : HashMatrix n l) (ψ : Bits n → ℂ)
    (x : Bits n) (y : Bits l) : ℂ :=
  let q := (hashOracle A).symm (x, y)
  if q.2 = 0 then ψ q.1 else 0

/-- Eq. (12): the original amplitude is assigned to the register value `A x`. -/
public theorem taggedAmplitude_eq {n l : ℕ} (A : HashMatrix n l) (ψ : Bits n → ℂ)
    (x : Bits n) (y : Bits l) :
    taggedAmplitude A ψ x y = if hashValue A x = y then ψ x else 0 := by
  simp [taggedAmplitude, hashOracle, sub_eq_zero, eq_comm]

/-- Born weight of the selected ancilla outcome when the prepared ket has unit norm. -/
public noncomputable def bucketWeight {n l : ℕ} (A : HashMatrix n l)
    (ψ : Bits n → ℂ) (y : Bits l) : ℝ :=
  ∑ x, Complex.normSq (taggedAmplitude A ψ x y)

/-- Postselecting a two-element support fiber keeps the two amplitudes,
with total Born weight equal to the sum of their squared magnitudes. -/
public theorem bucket_weight_pair {n l : ℕ} (A : HashMatrix n l) (S : Finset (Bits n))
    (ψ : Bits n → ℂ) (y : Bits l) (u v : Bits n) (huv : u ≠ v)
    (hψ : ∀ x ∉ S, ψ x = 0) (hf : S.filter (fun x => hashValue A x = y) = {u, v}) :
    bucketWeight A ψ y = Complex.normSq (ψ u) + Complex.normSq (ψ v) := by
  have htag (x : Bits n) : taggedAmplitude A ψ x y =
      if x ∈ S.filter (fun i => hashValue A i = y) then ψ x else 0 := by
    rw [taggedAmplitude_eq]
    by_cases hS : x ∈ S
    · simp [hS]
    · simp [hS, hψ x hS]
  unfold bucketWeight
  simp only [htag, apply_ite Complex.normSq, Complex.normSq_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hf, Finset.sum_pair huv]

/-- The equal-modulus phase states of Algorithm 1 give probability `2/k`
for an isolated two-element support fiber. -/
public theorem phase_bucket_weight {n l : ℕ} (A : HashMatrix n l) (S : Finset (Bits n))
    (ψ : Bits n → ℂ) (y : Bits l) (u v : Bits n) (huv : u ≠ v)
    (hψ : ∀ x ∉ S, ψ x = 0) (hflat : ∀ x ∈ S, Complex.normSq (ψ x) = 1 / (S.card : ℝ))
    (hf : S.filter (fun x => hashValue A x = y) = {u, v}) :
    bucketWeight A ψ y = 2 / (S.card : ℝ) := by
  have hu : u ∈ S.filter (fun x => hashValue A x = y) := by rw [hf]; simp
  have hv : v ∈ S.filter (fun x => hashValue A x = y) := by rw [hf]; simp
  rw [bucket_weight_pair A S ψ y u v huv hψ hf,
    hflat u (Finset.mem_filter.mp hu).1, hflat v (Finset.mem_filter.mp hv).1, ← add_div]
  norm_num

/-- The common normalization of the postselected ket preserves the
relative amplitude, hence also the relative phase, of the two inputs. -/
public theorem phase_bucket_ratio {n l : ℕ} (A : HashMatrix n l) (S : Finset (Bits n))
    (ψ : Bits n → ℂ) (y : Bits l) (u v : Bits n) (huv : u ≠ v)
    (hψ : ∀ x ∉ S, ψ x = 0) (hψu : ψ u ≠ 0)
    (hf : S.filter (fun x => hashValue A x = y) = {u, v}) :
    let N : ℂ := Real.sqrt (bucketWeight A ψ y)
    (taggedAmplitude A ψ v y / N) / (taggedAmplitude A ψ u y / N) = ψ v / ψ u := by
  have hu : u ∈ S.filter (fun x => hashValue A x = y) := by rw [hf]; simp
  have hv : v ∈ S.filter (fun x => hashValue A x = y) := by rw [hf]; simp
  have hP : 0 < bucketWeight A ψ y := by
    rw [bucket_weight_pair A S ψ y u v huv hψ hf]
    exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hψu) (Complex.normSq_nonneg _)
  have hN : (Real.sqrt (bucketWeight A ψ y) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hP).ne'
  dsimp only
  rw [taggedAmplitude_eq, taggedAmplitude_eq, ite_eq_left (Finset.mem_filter.mp hu).2,
    ite_eq_left (Finset.mem_filter.mp hv).2]
  field_simp [hN, hψu]

end QatlibQuantumMeasurement.Papers.SparseState26
