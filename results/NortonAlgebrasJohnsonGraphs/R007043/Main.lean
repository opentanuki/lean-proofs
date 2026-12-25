import OpenTanuki.Algebra.NaiveBounds
import Catalogue.NortonAlgebrasJohnsonGraphs

/-! Over every field of characteristic zero, the Norton product of the Johnson graph `J(n, 2)` has
tensor rank at most the square of the dimension `n * (n - 3) / 2` of the algebra: expanding both
factors in the basis writes the map with one product for each pair of basis elements. -/

namespace NortonAlgebrasJohnsonGraphs.R007043

open OpenTanuki Catalogue Module

/-- Over every field of characteristic zero, the Norton product of the Johnson graph `J(n, 2)` has
tensor rank at most `(n * (n - 3) / 2) ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] [CharZero F] :
    bilinearRank (nortonJohnsonProduct n F) ≤ (n * (n - 3) / 2) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (nortonJohnsonProduct n F)
  rw [finrank_eq_of_basis (NortonAlgebrasJohnsonGraphs.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end NortonAlgebrasJohnsonGraphs.R007043
