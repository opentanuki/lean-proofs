import OpenTanuki.Algebra.NaiveBounds
import Catalogue.GeneralLinearLieSuperalgebras

/-! Over every field, the supercommutator of the general linear Lie superalgebra `gl(m|n)` has
tensor rank at most the square of the dimension `(m + n) ^ 2` of the algebra: expanding both factors
in the basis writes the map with one product for each pair of basis elements. -/

namespace GeneralLinearLieSuperalgebras.R007038

open OpenTanuki Catalogue Module

/-- Over every field, the supercommutator of the general linear Lie superalgebra `gl(m|n)` has
tensor rank at most `((m + n) ^ 2) ^ 2`: one product for each pair of basis elements. -/
theorem main (m n : ℕ) (F : Type*) [Field F] :
    bilinearRank (generalLinearLieSuperbracket m n F) ≤ ((m + n) ^ 2) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (generalLinearLieSuperbracket m n F)
  rw [finrank_eq_of_basis (GeneralLinearLieSuperalgebras.basis m n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end GeneralLinearLieSuperalgebras.R007038
