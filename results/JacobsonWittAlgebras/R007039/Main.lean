import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JacobsonWittAlgebras

/-! Over every field of characteristic `p`, the bracket of the Jacobson-Witt algebra `W(n; 1)` has
tensor rank at most the square of the dimension `n * p ^ n` of the algebra: expanding both factors
in the basis writes the map with one product for each pair of basis elements. -/

namespace JacobsonWittAlgebras.R007039

open OpenTanuki Catalogue Module

/-- Over every field of characteristic `p`, the bracket of the Jacobson-Witt algebra `W(n; 1)` has
tensor rank at most `(n * p ^ n) ^ 2`: one product for each pair of basis elements. -/
theorem main (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    bilinearRank (jacobsonWittBracket n p F) ≤ (n * p ^ n) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (jacobsonWittBracket n p F)
  rw [finrank_eq_of_basis (JacobsonWittAlgebras.basis n p F)] at h
  exact le_of_le_of_eq h (sq _).symm

end JacobsonWittAlgebras.R007039
