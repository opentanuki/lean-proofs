import OpenTanuki.Catalogue.BilinearCounts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a quadratic algorithm for the product of a 2 × 2 matrix and
a 2 × 7 matrix uses at least 14 products of linear forms, one for each of its linearly independent
outputs. -/

namespace MatrixAlgebras.R000972

open OpenTanuki

/-- Over the field with three elements, every program for `⟨2, 2, 7⟩` uses at least 14 products. -/
theorem main :
    14 ≤ StraightLine.multiplicativeComplexity
      (Tensor.matMul 2 2 7 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_multiplicativeComplexity_matMul (ZMod 3) 2 2 7 (by norm_num))

end MatrixAlgebras.R000972
