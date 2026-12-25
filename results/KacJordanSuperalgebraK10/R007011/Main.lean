import OpenTanuki.Algebra.NaiveBounds
import Catalogue.KacJordanSuperalgebraK10

/-! Over every field in which `2` is invertible, multiplication in the Kac superalgebra `K_10` has
tensor rank at most the square of the dimension ten of the algebra: expanding both factors in the
basis writes the product with one multiplication for each pair of basis elements. -/

namespace KacJordanSuperalgebraK10.R007011

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, multiplication in the Kac superalgebra `K_10` has
tensor rank at most `100`: one product for each pair of basis elements. -/
theorem main (F : Type*) [Field F] [Invertible (2 : F)] :
    bilinearRank (kacSuperalgebraMultiplication F) ≤ 100 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := KacJordanSuperalgebraK10 F)
  rw [finrank_eq_of_basis (KacJordanSuperalgebraK10.basis F)] at h
  exact le_of_le_of_eq h (by norm_num)

end KacJordanSuperalgebraK10.R007011
