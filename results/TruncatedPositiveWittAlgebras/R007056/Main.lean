import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TruncatedPositiveWittAlgebras

/-! Over every field, the bracket of the truncated positive Witt algebra of dimension `n` has tensor
rank at most the square of the dimension `n` of the algebra: expanding both factors in the basis
writes the map with one product for each pair of basis elements. -/

namespace TruncatedPositiveWittAlgebras.R007056

open OpenTanuki Catalogue Module

/-- Over every field, the bracket of the truncated positive Witt algebra of dimension `n` has tensor
rank at most `n ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (truncatedPositiveWittBracket n F) ≤ n ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (truncatedPositiveWittBracket n F)
  rw [finrank_eq_of_basis (TruncatedPositiveWittAlgebras.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end TruncatedPositiveWittAlgebras.R007056
