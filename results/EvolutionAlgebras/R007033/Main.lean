import OpenTanuki.Algebra.NaiveBounds
import Catalogue.EvolutionAlgebras

/-! Over every field, multiplication in the evolution algebra of dimension `d` with structure matrix
`A` has tensor rank at most the square of the dimension `d` of the algebra: expanding both factors
in the basis writes the map with one product for each pair of basis elements. -/

namespace EvolutionAlgebras.R007033

open OpenTanuki Catalogue Module

/-- Over every field, multiplication in the evolution algebra of dimension `d` with structure matrix
`A` has tensor rank at most `d ^ 2`: one product for each pair of basis elements. -/
theorem main (d : ℕ) (F : Type*) [Field F] (A : Matrix (Fin d) (Fin d) F) :
    bilinearRank (evolutionAlgebraMultiplication d F A) ≤ d ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (evolutionAlgebraMultiplication d F A)
  rw [finrank_eq_of_basis (EvolutionAlgebras.basis d F A)] at h
  exact le_of_le_of_eq h (sq _).symm

end EvolutionAlgebras.R007033
