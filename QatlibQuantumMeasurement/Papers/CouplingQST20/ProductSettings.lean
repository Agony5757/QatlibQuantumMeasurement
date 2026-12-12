module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Counting conventional superconducting-qubit readout settings

Section II.B of arXiv:2006.15872v1 uses local settings `I, Rx, Ry` followed by
computational-basis readout. Name each setting by the nonidentity Pauli axis it
measures locally, ignoring its known sign. A product setting also gives the
identity marginals of its full-support Pauli word.
-/

namespace QatlibQuantumMeasurement.Papers.CouplingQST20

/-- One local readout axis per qubit. -/
public abbrev Setting (n : ℕ) := Fin n → Fin 3

/-- The Pauli word has an identity at an index carrying `none`. -/
public abbrev Word (n : ℕ) := Fin n → Option (Fin 3)

/-- Whether the word can be read from the product setting by taking identity marginals. -/
public def Reads {n : ℕ} (s : Setting n) (w : Word n) : Prop :=
  ∀ q a, w q = some a → s q = a

/-- A full-support Pauli word can be read only from the product setting with its axes. -/
public theorem reads_full_iff {n : ℕ} (s a : Setting n) :
    Reads s (fun q => some (a q)) ↔ s = a := by
  constructor
  · intro h
    exact funext (fun q => h q (a q) rfl)
  · intro h q b hb
    exact (congrFun h q).trans (Option.some.inj hb)

/-- The complete conventional family covers every Pauli word, including words
with identity factors. -/
public theorem full_family_reads {n : ℕ} (w : Word n) :
    ∃ s ∈ (Finset.univ : Finset (Setting n)), Reads s w := by
  refine ⟨fun q => (w q).getD 0, Finset.mem_univ _, ?_⟩
  intro q a hq
  simp [hq]

/-- All product settings are needed to cover the Pauli words in the conventional
readout model. The restriction concerns the measurement family in Section II.B. -/
public theorem covering_eq_univ {n : ℕ} (S : Finset (Setting n))
    (hcover : ∀ w : Word n, ∃ s ∈ S, Reads s w) : S = Finset.univ := by
  ext a
  constructor
  · intro _
    exact Finset.mem_univ a
  · intro _
    obtain ⟨s, hs, hread⟩ := hcover (fun q => some (a q))
    rwa [(reads_full_iff s a).mp hread] at hs

/-- Conclusion 1 and Eq. (5). Covering all Pauli words in the conventional
product family requires exactly `3^n` distinct settings. -/
public theorem covering_card {n : ℕ} (S : Finset (Setting n))
    (hcover : ∀ w : Word n, ∃ s ∈ S, Reads s w) : S.card = 3 ^ n := by
  rw [covering_eq_univ S hcover, Finset.card_univ]
  simpa only [Setting, Fintype.card_fin] using Fintype.card_pi_const (Fin 3) n

end QatlibQuantumMeasurement.Papers.CouplingQST20
