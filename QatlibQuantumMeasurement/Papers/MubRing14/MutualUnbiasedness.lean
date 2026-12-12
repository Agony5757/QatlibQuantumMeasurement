module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import QatlibQuantumMeasurement.Papers.MubRing14.FieldCircuit

/-! # Nine mutually unbiased bases from the field-based circuit of Fig. 1 -/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.MubRing14

open scoped Matrix

private theorem raw_gram : rawGeneratorᴴ * rawGenerator =
    (8 : GaussianInt) • (1 : Matrix Register Register GaussianInt) := by
  decide +kernel

private theorem scale_norm : Complex.normSq scale = 1 / 2 := by
  rw [scale, Complex.normSq_ofReal, ← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem complexify_adjoint (A : Matrix Register Register GaussianInt) :
    (complexify A)ᴴ = complexify Aᴴ := by
  apply Matrix.ext
  intro i j
  simp [complexify, Matrix.conjTranspose_apply, Complex.star_def, GaussianInt.toComplex_star]

private theorem complexify_mul (A B : Matrix Register Register GaussianInt) :
    complexify (A * B) = complexify A * complexify B := Matrix.map_mul (f := GaussianInt.toComplex)

private theorem complexify_scalar (z : GaussianInt) :
    complexify (z • (1 : Matrix Register Register GaussianInt)) =
      GaussianInt.toComplex z • (1 : Matrix Register Register ℂ) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [complexify, Matrix.smul_apply]
  · simp [complexify, Matrix.smul_apply, Matrix.one_apply_ne hij]

/-- The field-based Fig. 1 generator has orthonormal columns. -/
theorem generator_orthonormal : generatorᴴ * generator = 1 := by
  rw [generator, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    complexify_adjoint, ← complexify_mul, raw_gram, complexify_scalar, smul_smul]
  rw [show GaussianInt.toComplex (8 : GaussianInt) = (8 : ℂ) by
      simpa only [Nat.cast_ofNat] using map_natCast GaussianInt.toComplex 8,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  rw [map_pow, scale_norm]
  norm_num

private theorem power_orthonormal (n : ℕ) : (generator ^ n)ᴴ * generator ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((generator ^ n)ᴴ),
      ih, one_mul, generator_orthonormal]

-- The entries in the following calculation are powers of `i`, with their common
-- Gaussian-integer factor written separately. The matrix recurrences are checked exactly.
private def phaseTable (a : GaussianInt) (V : Register → Register → Fin 4) :
    Matrix Register Register GaussianInt :=
  a • (fun i j => (![1, gaussianI, -1, -gaussianI] : Fin 4 → GaussianInt) (V i j))

private def two : Matrix Register Register GaussianInt :=
  phaseTable ⟨2, 2⟩ ![![0, 0, 3, 1, 0, 2, 3, 3],
    ![0, 0, 1, 3, 2, 0, 3, 3],
    ![0, 2, 1, 1, 0, 0, 1, 3],
    ![2, 0, 1, 1, 0, 0, 3, 1],
    ![1, 3, 0, 0, 1, 1, 0, 2],
    ![1, 3, 2, 2, 3, 3, 0, 2],
    ![3, 3, 0, 2, 3, 1, 0, 0],
    ![1, 1, 0, 2, 3, 1, 2, 2]]

private def three : Matrix Register Register GaussianInt :=
  phaseTable 8 ![![1, 0, 1, 2, 0, 1, 0, 3],
    ![0, 3, 0, 1, 1, 2, 1, 0],
    ![2, 1, 0, 1, 3, 0, 1, 0],
    ![3, 2, 1, 2, 2, 3, 0, 3],
    ![1, 2, 3, 2, 2, 1, 0, 1],
    ![0, 1, 2, 1, 3, 2, 1, 2],
    ![0, 1, 0, 3, 3, 2, 3, 0],
    ![1, 2, 1, 0, 2, 1, 2, 3]]

private def four : Matrix Register Register GaussianInt :=
  phaseTable ⟨16, 16⟩ ![![0, 1, 0, 1, 2, 1, 0, 3],
    ![1, 0, 3, 2, 3, 0, 3, 0],
    ![1, 0, 3, 2, 1, 2, 1, 2],
    ![2, 3, 2, 3, 2, 1, 0, 3],
    ![3, 0, 1, 2, 1, 0, 1, 0],
    ![0, 3, 0, 3, 2, 3, 0, 1],
    ![0, 3, 0, 3, 0, 1, 2, 3],
    ![1, 2, 3, 0, 1, 0, 1, 0]]

private def eight : Matrix Register Register GaussianInt :=
  phaseTable ⟨1024, 1024⟩ ![![1, 1, 0, 0, 0, 2, 1, 3],
    ![1, 3, 0, 2, 0, 0, 1, 1],
    ![1, 1, 2, 2, 0, 2, 3, 1],
    ![1, 3, 2, 0, 0, 0, 3, 3],
    ![1, 1, 0, 0, 2, 0, 3, 1],
    ![1, 3, 0, 2, 2, 2, 3, 3],
    ![1, 1, 2, 2, 2, 0, 1, 3],
    ![1, 3, 2, 0, 2, 2, 1, 1]]

private theorem raw_two : rawGenerator * rawGenerator = two := by decide +kernel

private theorem raw_three : two * rawGenerator = three := by decide +kernel

private theorem raw_four : three * rawGenerator = four := by decide +kernel

private theorem raw_eight : four * four = eight := by decide +kernel

private def cycleScalar : GaussianInt := ⟨-8192, 8192⟩

private theorem raw_cycle : eight * rawGenerator =
    cycleScalar • (1 : Matrix Register Register GaussianInt) := by
  decide +kernel

private theorem raw_power_two : rawGenerator ^ 2 = two := by rw [pow_two, raw_two]

private theorem raw_power_three : rawGenerator ^ 3 = three := by
  rw [pow_succ, raw_power_two, raw_three]

private theorem raw_power_four : rawGenerator ^ 4 = four := by
  rw [pow_succ, raw_power_three, raw_four]

private theorem raw_power_eight : rawGenerator ^ 8 = eight := by
  calc
    rawGenerator ^ 8 = rawGenerator ^ (4 + 4) := rfl
    _ = rawGenerator ^ 4 * rawGenerator ^ 4 := pow_add _ _ _
    _ = eight := by rw [raw_power_four, raw_eight]

private theorem raw_first_four_norm (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4) (i j : Register) :
    ((rawGenerator ^ n) i j).norm = (8 : ℤ) ^ (n - 1) := by
  interval_cases n
  · rw [pow_one]
    have h : rawGenerator.map Zsqrtd.norm = (Matrix.of (fun _ _ => 1) : Matrix Register Register ℤ) := by
      decide +kernel
    exact congrFun (congrFun h i) j
  · rw [raw_power_two]
    have h : two.map Zsqrtd.norm = (Matrix.of (fun _ _ => 8) : Matrix Register Register ℤ) := by
      decide +kernel
    exact congrFun (congrFun h i) j
  · rw [raw_power_three]
    have h : three.map Zsqrtd.norm = (Matrix.of (fun _ _ => 64) : Matrix Register Register ℤ) := by
      decide +kernel
    exact congrFun (congrFun h i) j
  · rw [raw_power_four]
    have h : four.map Zsqrtd.norm = (Matrix.of (fun _ _ => 512) : Matrix Register Register ℤ) := by
      decide +kernel
    exact congrFun (congrFun h i) j

private theorem generator_power (n : ℕ) : generator ^ n = scale ^ (3 * n) • complexify (rawGenerator ^ n) := by
  rw [generator, smul_pow, ← pow_mul, complexify, complexify, Matrix.map_pow]

/-- The circuit returns to the starting basis after nine steps, up to scalar phase. -/
theorem generator_cycle : ∃ ζ : ℂ, Complex.normSq ζ = 1 ∧
    generator ^ 9 = ζ • (1 : Matrix Register Register ℂ) := by
  let ζ := scale ^ (3 * 9) * GaussianInt.toComplex cycleScalar
  refine ⟨ζ, ?_, ?_⟩
  · have h : cycleScalar.norm = 134217728 := by decide
    change Complex.normSq (scale ^ (3 * 9) * (cycleScalar : ℂ)) = 1
    rw [Complex.normSq_mul, map_pow Complex.normSq, scale_norm, ← GaussianInt.intCast_real_norm, h]
    norm_num
  · rw [generator_power, pow_succ rawGenerator 8, raw_power_eight, raw_cycle, complexify_scalar,
      smul_smul]

private theorem first_four_flat (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4) (i j : Register) :
    Complex.normSq ((generator ^ n) i j) = 1 / 8 := by
  rw [generator_power, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
    map_pow Complex.normSq, scale_norm]
  change (1 / 2 : ℝ) ^ (3 * n) * Complex.normSq (((rawGenerator ^ n) i j : GaussianInt) : ℂ) = _
  rw [← GaussianInt.intCast_real_norm, raw_first_four_norm n hn hn']
  interval_cases n <;> norm_num

private theorem all_nonzero_powers_flat (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 8) (i j : Register) :
    Complex.normSq ((generator ^ n) i j) = 1 / 8 := by
  by_cases h : n ≤ 4
  · exact first_four_flat n hn h i j
  · let m := 9 - n
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hm' : m ≤ 4 := by dsimp [m]; omega
    have hmn : m + n = 9 := by dsimp [m]; omega
    obtain ⟨ζ, hζ, hcycle⟩ := generator_cycle
    have hg : generator ^ m * generator ^ n = ζ • (1 : Matrix Register Register ℂ) := by
      rw [← pow_add, hmn, hcycle]
    have hrew := congrArg (fun M => (generator ^ m)ᴴ * M) hg
    simp only [← Matrix.mul_assoc, power_orthonormal, one_mul, Matrix.mul_smul, mul_one] at hrew
    rw [hrew, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, hζ, one_mul, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.normSq_conj, first_four_flat m hm hm' j i]

/-- The columns of a circuit power, starting at the computational basis. -/
noncomputable def basisMatrix (k : Fin 9) : Matrix Register Register ℂ := generator ^ k.val

/-- Every basis in the cyclic construction is orthonormal. -/
theorem basisMatrix_orthonormal (k : Fin 9) : (basisMatrix k)ᴴ * basisMatrix k = 1 :=
  power_orthonormal k.val

private theorem ordered_overlap (a b : Fin 9) (hab : a < b) (i j : Register) :
    Complex.normSq (((basisMatrix a)ᴴ * basisMatrix b) i j) = 1 / 8 := by
  have hlt : a.val < b.val := hab
  have hb := b.isLt
  have hsplit : generator ^ b.val = generator ^ a.val * generator ^ (b.val - a.val) := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le]
  rw [basisMatrix, basisMatrix, hsplit, ← Matrix.mul_assoc, power_orthonormal, one_mul]
  exact all_nonzero_powers_flat _ (by omega) (by omega) i j

/-- Eq. (2.1) for all nine field-based bases of Fig. 1, with exact overlap `1/8`. -/
theorem basisMatrix_mutuallyUnbiased (a b : Fin 9) (hab : a ≠ b) (i j : Register) :
    Complex.normSq (((basisMatrix a)ᴴ * basisMatrix b) i j) = 1 / 8 := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact ordered_overlap a b h i j
  · have hflip : (basisMatrix a)ᴴ * basisMatrix b = ((basisMatrix b)ᴴ * basisMatrix a)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hflip, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
    exact ordered_overlap b a h j i

end QatlibQuantumMeasurement.Papers.MubRing14
