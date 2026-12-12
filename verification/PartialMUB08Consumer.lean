module

import QatlibQuantumMeasurement.Papers.PartialMUB08.PartialMUB
import QatlibQuantumMeasurement.Papers.PartialMUB08.GaloisFieldMUB

namespace PartialMUB08Consumer

open QatlibQuantumMeasurement.Papers.PartialMUB08
open scoped Matrix Kronecker

-- Appendix A, Eqs. (A1)-(A3): odd prime-power Galois-field MUBs and two-particle projection
example (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod (ringChar F)) F] (h2 : (2 : F) ≠ 0) :
    IsMUB (galoisMUB F) :=
  galoisMUB_isMUB F h2

example (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod (ringChar F)) F] (b b₁ b₂ c c₁ c₂ m : F)
    (hb : b₁ + b₂ = b) (hc : c₁ + c₂ = c) :
    (∑ n : F, star ((galoisMUB F).amp b₁ c₁ n) * twoPart (galoisMUB F) b c 0 n m) =
      ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)⁻¹ * (galoisMUB F).amp b₂ c₂ m :=
  galoisTwoPart_proj F b b₁ b₂ c c₁ c₂ hb hc m

-- Sec. II, Eqs. (2.1)-(2.11): odd-prime MUB, Schwinger operators, spectral decomposition,
-- commuting Hermitian pair, two-particle eigenvalue, projection, and p. 2 b₁ = b₂ witness
example (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsMUB (primeMUB p) :=
  primeMUB_isMUB p hp2

example (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b : ZMod p) :
    schwingerXZPow p b =
      Matrix.of fun m n =>
        ∑ c : ZMod p, zmodRootOfUnity p c *
          (primeMUB p).amp b c m * star ((primeMUB p).amp b c n) :=
  schwingerXZPow_spectral_decomp p hp2 b

example (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    let U : Matrix (ZMod p) (ZMod p) ℂ := schwingerXZPow p b
    let M₁ : Matrix (ZMod p) (ZMod p) ℂ := U + Uᴴ
    let M₂ : Matrix (ZMod p) (ZMod p) ℂ := Complex.I • (U - Uᴴ)
    M₁.IsHermitian ∧ M₂.IsHermitian ∧ M₁ * M₂ = M₂ * M₁ :=
  schwinger_M1_M2_hermitian_commute p b

example (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b b₁ b₂ c s : ZMod p) (hb : b₁ + b₂ = b) :
    schwingerXZPow p b₁ * twoPart (primeMUB p) b c s * (schwingerXZPow p b₂)ᵀ =
      zmodRootOfUnity p (c + b₂ * s) • twoPart (primeMUB p) b c s :=
  twoPart_primeMUB_eigenstate p hp2 b b₁ b₂ c s hb

example (p : ℕ) [Fact p.Prime] (b b₁ b₂ c c₁ c₂ m : ZMod p)
    (hb : b₁ + b₂ = b) (hc : c₁ + c₂ = c) :
    (∑ n : ZMod p, star ((primeMUB p).amp b₁ c₁ n) * twoPart (primeMUB p) b c 0 n m) =
      ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ * (primeMUB p).amp b₂ c₂ m :=
  primeTwoPart_proj p b b₁ b₂ c c₁ c₂ hb hc m

example (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b : ZMod p) :
    ∃! b₁ : ZMod p, b₁ + b₁ = b :=
  odd_prime_equal_basis_label_exists p hp2 b

-- Footnote [14] (pp. 4-5): Weyl-commuting Schwinger tensor operators force entanglement
example (p : ℕ) [Fact p.Prime] {b₁ b₂ b₁' b₂' : ZMod p}
    (hb : b₁ + b₂ = b₁' + b₂') (hne : b₁ ≠ b₁') :
    (schwingerXZPow p b₁ ⊗ₖ schwingerXZPow p b₂) *
        (schwingerXZPow p b₁' ⊗ₖ schwingerXZPow p b₂') =
      (schwingerXZPow p b₁' ⊗ₖ schwingerXZPow p b₂') *
        (schwingerXZPow p b₁ ⊗ₖ schwingerXZPow p b₂) ∧
    ∀ (x y : ZMod p → ℂ) (lam μ : ℂ), x ≠ 0 → y ≠ 0 →
      schwingerXZPow p b₁ * Matrix.of (fun i j => x i * y j) * (schwingerXZPow p b₂)ᵀ =
        lam • Matrix.of (fun i j => x i * y j) →
      schwingerXZPow p b₁' * Matrix.of (fun i j => x i * y j) * (schwingerXZPow p b₂')ᵀ =
        μ • Matrix.of (fun i j => x i * y j) →
      False :=
  schwinger_kronecker_commute_and_entangled p hb hne

end PartialMUB08Consumer
