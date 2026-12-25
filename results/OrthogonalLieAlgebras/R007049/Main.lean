import OpenTanuki.Algebra.NaiveBounds
import Catalogue.OrthogonalLieAlgebras

/-! Over every field, the bracket of the orthogonal Lie algebra `so_n(F)` has tensor rank at most
the square of the dimension `n * (n - 1) / 2` of the algebra: expanding both factors in the basis
writes the map with one product for each pair of basis elements. -/

namespace OrthogonalLieAlgebras.R007049

open OpenTanuki Catalogue Module

/-- Over every field, the bracket of the orthogonal Lie algebra `so_n(F)` has tensor rank at most
`(n * (n - 1) / 2) ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (orthogonalLieBracket n F) ≤ (n * (n - 1) / 2) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (orthogonalLieBracket n F)
  rw [finrank_eq_of_basis (OrthogonalLieAlgebras.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end OrthogonalLieAlgebras.R007049
