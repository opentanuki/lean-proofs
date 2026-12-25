import OpenTanuki.Algebra.NaiveBounds
import Catalogue.JordanSuperalgebrasDt

/-! Over every field in which `2` is invertible, multiplication in the Jordan superalgebra `D_t` has
tensor rank at most the square of the dimension four of the algebra: expanding both factors in the
basis writes the product with one multiplication for each pair of basis elements. -/

namespace JordanSuperalgebrasDt.R007009

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, multiplication in the Jordan superalgebra `D_t` has
tensor rank at most `16`: one product for each pair of basis elements. -/
theorem main (F : Type*) [Field F] [Invertible (2 : F)] (t : F) :
    bilinearRank (jordanSuperalgebraDtMultiplication F t) ≤ 16 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := JordanSuperalgebrasDt F t)
  rw [finrank_eq_of_basis (JordanSuperalgebrasDt.basis F t)] at h
  exact le_of_le_of_eq h (by norm_num)

end JordanSuperalgebrasDt.R007009
