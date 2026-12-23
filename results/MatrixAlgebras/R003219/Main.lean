import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies an upper triangular
matrix by a lower triangular matrix, both of size `5 × 5`, with at most `110` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `55` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003219

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `110`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (upperEntry 5) (lowerEntry 5)) ≤ 110 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003219
