import OpenTanuki.Catalogue.BilinearCounts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a quadratic algorithm for the product of a 2 × 2 matrix and
a 2 × 5 matrix uses at least 10 products of linear forms, one for each of its linearly independent
outputs. -/

namespace MatrixAlgebras.R000928

open OpenTanuki

/-- Over the field with three elements, every program for `⟨2, 2, 5⟩` uses at least 10 products. -/
theorem main :
    10 ≤ StraightLine.multiplicativeComplexity
      (Tensor.matMul 2 2 5 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_multiplicativeComplexity_matMul (ZMod 3) 2 2 5 (by norm_num))

end MatrixAlgebras.R000928
