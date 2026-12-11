module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.OverlapTomo21

/-! ## Covering families for local overlapping tomography

Combinatorial core of Sec. II of arXiv:2112.03924v1. A setting assigns to each of `n`
sites a local basis label in `Fin q`; a family is `k`-covering when every `k`-subset of
sites sees all `q ^ k` local strings. Expanding an `(n,k)` hash family gives a covering
family, and a marginally consistent covering pool reconstructs the `k`-RDM table of every
`k`-subset simultaneously. -/

/-- A family of joint measurement settings `F` indexed by `ι` is `k`-covering when every
`k`-subset `S` of the `n` sites sees every one of the `q ^ k` local basis strings: the
restriction map `t ↦ (i ↦ F t i)` from the pool to `S → Fin q` is surjective. This is the
covering-family property used in Sec. II of 2112.03924v1. -/
public def IsCovering {ι : Type*} {n q : ℕ} (F : ι → Fin n → Fin q) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → ∀ b : S → Fin q, ∃ t : ι, ∀ i : S, F t i.1 = b i

/-- An `(n, k)` hash family, the objects of Refs. [24,26] used in Sec. II A: a finite set
of functions `Fin n → Fin k`, each injective on every `k`-subset. -/
public def IsHashFamily {n k : ℕ} (H : Finset (Fin n → Fin k)) : Prop :=
  ∀ h ∈ H, ∀ S : Finset (Fin n), S.card = k → ∀ i ∈ S, ∀ j ∈ S, h i = h j → i = j

/-- Expansion of a hash family into measurement settings: the setting `(h, c)` measures
site `i` in the local basis `c (h i)`, for `c : Fin k → Fin q`. -/
public def hashExpansion {n k q : ℕ} (H : Finset (Fin n → Fin k)) :
    ({h : Fin n → Fin k // h ∈ H} × (Fin k → Fin q)) → Fin n → Fin q :=
  fun t i => t.2 (t.1.1 i)

/-- Sec. II A, hash functions `(n,k)` (Refs. [24,26]): for `q > 0`, expanding a nonempty
`(n,k)` hash family with all `q ^ k` local basis strings is `k`-covering. On a `k`-subset
`S` each hash is injective, hence bijective onto `Fin k`, so every local string
`b : S → Fin q` is realised by `c = b ∘ h⁻¹`. -/
public theorem hashFamily_expansion_isCovering {n k q : ℕ} {H : Finset (Fin n → Fin k)}
    (hH : H.Nonempty) (hInj : IsHashFamily H) (hq : 0 < q) :
    IsCovering (hashExpansion (q := q) H) k := by
  classical
  intro S hS b
  obtain ⟨h, hh⟩ := hH
  refine ⟨(⟨h, hh⟩, fun a =>
    if ha : ∃ j : Fin n, j ∈ S ∧ h j = a then
      b ⟨Classical.choose ha, (Classical.choose_spec ha).1⟩
    else ⟨0, hq⟩), ?_⟩
  intro i
  have hex : ∃ j : Fin n, j ∈ S ∧ h j = h i.1 := ⟨i.1, i.2, rfl⟩
  have hchoose : (⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ : S) = i :=
    Subtype.ext (hInj h hh S hS (Classical.choose hex) (Classical.choose_spec hex).1
      i.1 i.2 (Classical.choose_spec hex).2)
  show (if ha : ∃ j : Fin n, j ∈ S ∧ h j = h i.1 then
      b ⟨Classical.choose ha, (Classical.choose_spec ha).1⟩ else ⟨0, hq⟩) = b i
  simp only [hex, ↓reduceDIte]
  exact congrArg b hchoose

/-- Sec. II A and Table I: expanding `|H|` hash functions with `q` local bases gives
exactly `|H| * q ^ k` settings (for qubits, `|H| * 3 ^ k`), the exact count of the shared
pool; one labelling gives `q ^ k`. -/
public theorem hashFamily_expansion_settingCount {n k q : ℕ} (H : Finset (Fin n → Fin k)) :
    Fintype.card ({h : Fin n → Fin k // h ∈ H} × (Fin k → Fin q)) = H.card * q ^ k := by
  simp [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

/-- Sec. II A, defining property of a covering family: restriction of the pool to any
`k`-subset `S` is surjective onto `S → Fin q`, i.e. every `k`-subset sees all `q ^ k`
local strings. -/
public theorem covering_restriction_surjective {ι : Type*} {n q k : ℕ}
    {F : ι → Fin n → Fin q} (hF : IsCovering F k) {S : Finset (Fin n)} (hS : S.card = k) :
    Function.Surjective (fun t : ι => fun i : S => F t i.1) := by
  intro b
  obtain ⟨t, ht⟩ := hF S hS b
  exact ⟨t, funext fun i => ht i⟩

/-- Sec. II A and Sec. III A 1 (below Eq. (3)): a `k`-covering pool needs at least `q ^ k`
settings, since a fixed `k`-subset must display all `q ^ k` local strings; for qubits this
is the `3 ^ k` lower bound matched by the string scheme. -/
public theorem covering_settingCount_ge {ι : Type*} [Fintype ι] {n q k : ℕ}
    {F : ι → Fin n → Fin q} (hF : IsCovering F k) {S : Finset (Fin n)} (hS : S.card = k) :
    q ^ k ≤ Fintype.card ι := by
  have hcard : Fintype.card (S → Fin q) = q ^ k := by
    simp [hS, Fintype.card_fin]
  rw [← hcard]
  exact Fintype.card_le_of_surjective (f := fun t : ι => fun i : S => F t i.1)
    (covering_restriction_surjective hF hS)

/-- Sec. III A 1, Eq. (3) and Table I (String): one `k`-labelling with three Pauli bases
per label gives exactly `N = 3 ^ k` settings, independent of the system size `n`. -/
public theorem stringScheme_settingCount (k : ℕ) :
    Fintype.card (Fin k → Fin 3) = 3 ^ k := by
  simp

/-- Table I: an `L`-labelling scheme has `L * 3 ^ k` settings, covering the string
(`L = 1`), ring (`L = 2`) and torus (`L = 3`) rows. -/
public theorem labelings_settingCount (L k : ℕ) :
    Fintype.card (Fin L × (Fin k → Fin 3)) = L * 3 ^ k := by
  simp [Fintype.card_prod]

/-- Sec. III A 1, Eq. (4) and Table I (Ring): the two labellings `a` and `b` give
`N = 2 * 3 ^ k` settings. -/
public theorem ringScheme_settingCount (k : ℕ) :
    Fintype.card (Fin 2 × (Fin k → Fin 3)) = 2 * 3 ^ k :=
  labelings_settingCount 2 k

/-- Sec. III A 1, Eqs. (6)-(8) and Table I (Torus): the three labellings `a`, `b`, `c`
give `N = 3 * 3 ^ k = 3 ^ (k + 1)` settings. -/
public theorem torusScheme_settingCount (k : ℕ) :
    Fintype.card (Fin 3 × (Fin k → Fin 3)) = 3 ^ (k + 1) := by
  rw [labelings_settingCount 3 k, pow_succ]
  ring

/-- The Pauli/basis table of the `k`-RDM on `S`, read from a global expectation table `E`
by identity extension: a local string `b : S → Fin q` is extended by the identity label
`id` outside `S`, giving the `q ^ k` entries of the reduced state. -/
public def localTable {n q : ℕ} (E : (Fin n → Fin q) → ℂ) (S : Finset (Fin n)) (id : Fin q) :
    (S → Fin q) → ℂ :=
  fun b => E (fun i => if hi : i ∈ S then b ⟨i, hi⟩ else id)

/-- Sec. II A, partial trace and identity extension: for `S ⊆ T`, the `S`-table is the
`T`-table evaluated on the string that agrees with `b` on `S` and is the identity on the
complement of `S` in `T`; this is the table form of the partial-trace identity
`Tr_{T - S}(ρ_T) = ρ_S`. -/
public theorem localTable_marginal {n q : ℕ} {E : (Fin n → Fin q) → ℂ}
    {S T : Finset (Fin n)} (hST : S ⊆ T) (id : Fin q) (b : S → Fin q) :
    localTable E S id b =
      localTable E T id (fun i : T => if hi : i.1 ∈ S then b ⟨i.1, hi⟩ else id) := by
  unfold localTable
  have h : (fun i : Fin n => if hi : i ∈ S then b ⟨i, hi⟩ else id) =
      fun i : Fin n =>
        if hi : i ∈ T then (if hi' : i ∈ S then b ⟨i, hi'⟩ else id) else id := by
    funext i
    by_cases hiS : i ∈ S
    · have hiT : i ∈ T := hST hiS
      simp [hiS, hiT]
    · by_cases hiT : i ∈ T <;> simp [hiS, hiT]
  exact congrArg E h

/-- Sec. II A, identity simulation: a string that uses arbitrary Pauli matrices outside
`S` but agrees with `b` on `S` yields the same `k`-RDM entry as the identity-extended
string, since the identity is simulated by marginalising a Pauli measurement. -/
public theorem localTable_eq_of_agrees {n q : ℕ} {E : (Fin n → Fin q) → ℂ}
    {S : Finset (Fin n)} (id : Fin q) (b : S → Fin q) {c : Fin n → Fin q}
    (hc : ∀ i : S, c i.1 = b i) :
    localTable E S id b = E (fun i => if _hi : i ∈ S then c i else id) := by
  unfold localTable
  have h : (fun i : Fin n => if hi : i ∈ S then b ⟨i, hi⟩ else id) =
      fun i : Fin n => if _hi : i ∈ S then c i else id := by
    funext i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      exact (hc ⟨i, hi⟩).symm
    · simp only [hi, ↓reduceDIte]
  exact congrArg E h

/-- The `k`-RDM table reconstructed from a shared pool: for each local string `b`, choose
a pool setting whose restriction to `S` is `b` and read off its `S`-table. -/
public noncomputable def reconstructedTable {ι : Type*} {n q : ℕ} (F : ι → Fin n → Fin q)
    (P : ι → (S : Finset (Fin n)) → (S → Fin q) → ℂ)
    {k : ℕ} (hF : IsCovering F k) (S : Finset (Fin n)) (hS : S.card = k) :
    (S → Fin q) → ℂ :=
  fun b => P (Classical.choose (hF S hS b)) S b

/-- Sec. II A and Sec. III, marginal consistency of the pool: if two settings agree on
`S`, their `S`-tables coincide, so the reconstructed `S`-table is independent of which
covering setting realises a local string `b`. -/
public theorem reconstructedTable_eq_of_agree {ι : Type*} {n q : ℕ}
    {F : ι → Fin n → Fin q}
    {P : ι → (S : Finset (Fin n)) → (S → Fin q) → ℂ}
    (hcons : ∀ (t t' : ι) (S : Finset (Fin n)),
      (∀ i : S, F t i.1 = F t' i.1) → P t S = P t' S)
    {k : ℕ} (hF : IsCovering F k) {S : Finset (Fin n)} (hS : S.card = k)
    (t : ι) (b : S → Fin q) (ht : ∀ i : S, F t i.1 = b i) :
    reconstructedTable F P hF S hS b = P t S b := by
  show P (Classical.choose (hF S hS b)) S b = P t S b
  have hspec : ∀ i : S, F (Classical.choose (hF S hS b)) i.1 = b i :=
    Classical.choose_spec (hF S hS b)
  have h : P (Classical.choose (hF S hS b)) S = P t S :=
    hcons _ _ S (fun i => (hspec i).trans (ht i).symm)
  exact congrFun h b

/-- Sec. II A and Sec. III: under the identity-simulation model, in which each matching
pool setting reproduces the identity-extended global table, the reconstructed `k`-RDM
table is exactly the true table `localTable E S id`. -/
public theorem reconstructedTable_eq_localTable {ι : Type*} {n q : ℕ}
    {F : ι → Fin n → Fin q} {E : (Fin n → Fin q) → ℂ} {id : Fin q}
    {P : ι → (S : Finset (Fin n)) → (S → Fin q) → ℂ}
    (hmodel : ∀ (t : ι) (S : Finset (Fin n)) (b : S → Fin q),
      (∀ i : S, F t i.1 = b i) → P t S b = localTable E S id b)
    {k : ℕ} (hF : IsCovering F k) {S : Finset (Fin n)} (hS : S.card = k)
    (b : S → Fin q) :
    reconstructedTable F P hF S hS b = localTable E S id b := by
  have hspec : ∀ i : S, F (Classical.choose (hF S hS b)) i.1 = b i :=
    Classical.choose_spec (hF S hS b)
  show P (Classical.choose (hF S hS b)) S b = localTable E S id b
  exact hmodel _ S b hspec

/-- Sec. III, simultaneous reconstruction: one shared, marginally consistent `k`-covering
pool determines the `k`-RDM table of every `k`-subset at once, with each entry obtained
from any pool setting whose restriction to `S` is the desired local string. -/
public theorem simultaneous_reconstruction {ι : Type*} {n q : ℕ}
    {F : ι → Fin n → Fin q}
    {P : ι → (S : Finset (Fin n)) → (S → Fin q) → ℂ}
    (hcons : ∀ (t t' : ι) (S : Finset (Fin n)),
      (∀ i : S, F t i.1 = F t' i.1) → P t S = P t' S)
    {k : ℕ} (hF : IsCovering F k) :
    ∃ ρ : (S : Finset (Fin n)) → S.card = k → (S → Fin q) → ℂ,
      ∀ (S : Finset (Fin n)) (hS : S.card = k) (t : ι) (b : S → Fin q),
        (∀ i : S, F t i.1 = b i) → ρ S hS b = P t S b := by
  exact ⟨fun S hS => reconstructedTable F P hF S hS,
    fun S hS t b ht => reconstructedTable_eq_of_agree hcons hF hS t b ht⟩

end QatlibQuantumMeasurement.Papers.OverlapTomo21
