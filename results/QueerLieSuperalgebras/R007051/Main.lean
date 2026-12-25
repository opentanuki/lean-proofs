import OpenTanuki.Algebra.NaiveBounds
import Catalogue.QueerLieSuperalgebras

/-! Over every field, the supercommutator of the queer Lie superalgebra `q(n)` has tensor rank at
most the square of the dimension `2 * n ^ 2` of the algebra: expanding both factors in the basis
writes the map with one product for each pair of basis elements. -/

namespace QueerLieSuperalgebras.R007051

open OpenTanuki Catalogue Module

/-- Over every field, the supercommutator of the queer Lie superalgebra `q(n)` has tensor rank at
most `(2 * n ^ 2) ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (queerLieSuperbracket n F) ≤ (2 * n ^ 2) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (queerLieSuperbracket n F)
  rw [finrank_eq_of_basis (QueerLieSuperalgebras.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end QueerLieSuperalgebras.R007051
