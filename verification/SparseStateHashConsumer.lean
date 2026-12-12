module

import QatlibQuantumMeasurement.Papers.SparseState26.LinearPhaseHash

open QatlibQuantumMeasurement.Papers.SparseState26

private def origin : Bits 2 := 0

private def firstFlip : Bits 2 := Pi.single 0 1

private def secondFlip : Bits 2 := Pi.single 1 1

private def support : Finset (Bits 2) := {origin, firstFlip, secondFlip}

/-- Two explicit independent differences collide jointly with the origin
with probability `1/64` for the three-bit hash used at support size three. -/
private theorem explicit_joint_collision :
    uniformProbability (fun A : HashMatrix 2 3 =>
      hashValue A firstFlip = hashValue A origin ∧ hashValue A secondFlip = hashValue A origin) =
      1 / 64 := by
  rw [joint_collision_probability origin firstFlip secondFlip (by decide) (by decide) (by decide)]
  norm_num

/-- The isolated pair has the single-hash probability bound from Lemma 2.3. -/
private theorem explicit_isolated_pair :
    1 / 16 ≤ uniformProbability (fun A : HashMatrix 2 3 => IsolatedPair support A origin firstFlip) := by
  have h :=
    isolated_pair_probability_lower (l := 3) support origin firstFlip (by decide) (by decide)
  norm_num at h ⊢
  exact h

private def secondCoordinate : HashMatrix 2 3 :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

private noncomputable def phaseInput (x : Bits 2) : ℂ :=
  if x = firstFlip then Complex.I / 2 else 1 / 2

private theorem zero_fiber :
    (Finset.univ : Finset (Bits 2)).filter (fun x => hashValue secondCoordinate x = 0) =
      {origin, firstFlip} := by
  decide

private theorem phase_input_flat (x : Bits 2) :
    Complex.normSq (phaseInput x) = 1 / ((Finset.univ : Finset (Bits 2)).card : ℝ) := by
  have hcard : (Finset.univ : Finset (Bits 2)).card = 4 := by
    simp [Bits, ZMod.card]
  rw [hcard]
  by_cases hx : x = firstFlip <;>
    norm_num [phaseInput, hx, Complex.normSq, Complex.div_re, Complex.div_im]

/-- The concrete ancilla measurement gives the two-element fiber probability
`1/2` and preserves the relative amplitude `I`. -/
private theorem measured_pair :
    let N : ℂ := Real.sqrt (bucketWeight secondCoordinate phaseInput 0)
    bucketWeight secondCoordinate phaseInput 0 = 1 / 2 ∧
      (taggedAmplitude secondCoordinate phaseInput firstFlip 0 / N) /
        (taggedAmplitude secondCoordinate phaseInput origin 0 / N) = Complex.I := by
  have huv : origin ≠ firstFlip := by decide
  have hs : ∀ x ∉ (Finset.univ : Finset (Bits 2)), phaseInput x = 0 := by simp
  let S : Finset (Bits 2) := Finset.univ
  constructor
  · rw [phase_bucket_weight secondCoordinate S phaseInput 0 origin firstFlip huv hs
      (fun x _ => phase_input_flat x) zero_fiber]
    change 2 / ((Finset.univ : Finset (Bits 2)).card : ℝ) = _
    norm_num [Bits, ZMod.card]
  · have hp : phaseInput origin ≠ 0 := by
      norm_num [phaseInput, huv]
    have h := phase_bucket_ratio secondCoordinate S phaseInput 0 origin firstFlip huv hs hp zero_fiber
    dsimp only at h ⊢
    rw [h]
    rw [show phaseInput firstFlip = Complex.I / 2 by simp [phaseInput],
      show phaseInput origin = 1 / 2 by simp [phaseInput, huv]]
    field_simp
