import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Standard.TwoByTwo
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a quadratic algorithm for the product of a 2 × 2 matrix and
a 2 × 3 matrix uses at least 6 products of linear forms, half of the tensor rank bound 11 rounded
up. -/

namespace MatrixAlgebras.R000884

open OpenTanuki

/-- Over the field with three elements, every program for `⟨2, 2, 3⟩` uses at least 6 products. -/
theorem main :
    6 ≤ StraightLine.multiplicativeComplexity
      (Tensor.matMul 2 2 3 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_multiplicativeComplexity_of_le_tensorRank _ (tensorRank_matMul_two_two (F := ZMod 3) 3).ge)

end MatrixAlgebras.R000884
