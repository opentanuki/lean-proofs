import OpenTanuki.RepresentationTheory.CondonShortley

/-! Checks of the Condon–Shortley coefficients by Racah's formula. The values are those of sympy's
`CG`, against which the formula is validated for all spins `j₁, j₂, J ≤ 4` (integer and half
integer) by `check_condon_shortley.py` in the agent's scratch directory, which also checks the
identity between the transvectant coefficients and the Racah sum. -/

namespace OpenTanuki.Tests.CondonShortley

open OpenTanuki OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.CondonShortley
open OpenTanuki.FieldTheory OpenTanuki.FieldTheory.MultiQuadFast

/-- The radicands `2, 3, 5, 7, 11, 13`, enough for all spins at most four. -/
def primes : Fin 6 → ℚ := ![2, 3, 5, 7, 11, 13]

theorem primes_nonneg : ∀ t, 0 ≤ primes t := by decide

/-- `⟨1 0; 1 0 | 0 0⟩ = -1/√3 = -√3/3`: the term `-1/3` at the label of `√3`. -/
example : coeffTerms primes 2 2 0 1 1 0 = [(2, -1/3)] := by decide +kernel

example : checkTerms primes 2 2 0 1 1 0 = true := by decide +kernel

/-- `⟨1 0; 1 0 | 0 0⟩ = -√3/3` as a real number. -/
example : coeff 2 2 0 1 1 0 = -(1 / 3) * Real.sqrt 3 := by
  rw [← realEmbedding_coeffTerms primes primes_nonneg (by decide +kernel),
    show coeffTerms primes 2 2 0 1 1 0 = [(2, -1/3)] by decide +kernel,
    realEmbedding_ofTerms_single primes primes_nonneg (by norm_num)]
  simp [Fin.prod_univ_succ, primes, Nat.testBit]
  ring

/-- `⟨1 1; 1 0 | 2 1⟩ = 1/√2`: the term `1/2` at the label of `√2`. -/
example : coeffTerms primes 2 2 4 2 1 3 = [(1, 1/2)] := by decide +kernel

/-- `⟨2 0; 2 0 | 2 0⟩ = -√14/7`, and `⟨4 0; 4 0 | 4 0⟩ = 9√2002/1001` with `2002 = 2·7·11·13`. -/
example : coeffTerms primes 4 4 4 2 2 2 = [(9, -1/7)] := by decide +kernel

example : coeffTerms primes 8 8 8 4 4 4 = [(57, 9/1001)] := by decide +kernel

example : checkTerms primes 8 8 8 4 4 4 = true := by decide +kernel

/-- Half-integer spins: `⟨1/2 1/2; 1/2 -1/2 | 0 0⟩ = 1/√2`. -/
example : coeffTerms primes 1 1 0 1 0 0 = [(1, 1/2)] := by decide +kernel

/-- The Condon–Shortley coupling of two vectors to a vector at `M = 0` is a unit vector:
`∑_(m₁,m₂) ⟨1 m₁; 1 m₂ | 1 0⟩² = 1`, computed in the multiquadratic field by sparse
multiplication. -/
example : ofTerms primes ((List.finRange 3).flatMap fun i => (List.finRange 3).flatMap fun j =>
      mul primes (coeffTerms primes 2 2 2 i j 1) (coeffTerms primes 2 2 2 i j 1)) =
    ofTerms primes [(0, 1)] :=
  ofTerms_eq_of_beq (a := primes) (by decide +kernel)

/-- The Condon–Shortley tensor of SO(3) for three vectors is a normalization of the rational
Clebsch–Gordan tensor over `ℂ`, with the same border rank. -/
noncomputable example : CGNormalization ℂ 1 1 1 := CGNormalization.condonShortley (by decide)

example : borderRank (condonShortleySO3 2 2 2) = borderRank (clebschGordan 2 2 2) :=
  borderRank_condonShortleySO3 (by decide)

example : borderRank (condonShortley 1 1 2) = borderRank (clebschGordanSU2 1 1 2) :=
  borderRank_condonShortley (by decide)

end OpenTanuki.Tests.CondonShortley
