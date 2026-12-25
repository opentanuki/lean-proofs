import OpenTanuki.Algebra.NaiveBounds
import Catalogue.NortonSakumaAlgebra3a

/-! Over every field of characteristic zero, multiplication in the Norton-Sakuma algebra `3A` has
tensor rank at most the square of the dimension four of the algebra: expanding both factors in the
basis writes the product with one multiplication for each pair of basis elements. -/

namespace NortonSakumaAlgebra3a.R007017

open OpenTanuki Catalogue Module

/-- Over every field of characteristic zero, multiplication in the Norton-Sakuma algebra `3A` has
tensor rank at most `16`: one product for each pair of basis elements. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    bilinearRank (nortonSakuma3aMultiplication F) ≤ 16 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := NortonSakumaAlgebra3a F)
  rw [finrank_eq_of_basis (NortonSakumaAlgebra3a.basis F)] at h
  exact le_of_le_of_eq h (by norm_num)

end NortonSakumaAlgebra3a.R007017
