import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a symmetric matrix by a
skew-symmetric matrix with zero diagonal, both of size `5 × 5`, with at most `200` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `100` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003171

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `200`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (symmetricEntry 5) (skewEntry 5)) ≤ 200 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003171
