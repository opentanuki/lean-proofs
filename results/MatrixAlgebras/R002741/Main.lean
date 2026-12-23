import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a symmetric matrix by a
diagonal-plus-skew matrix, both of size `3 × 3`, with at most `54` additions, subtractions,
products, and scalar multiplications, one product and one addition or subtraction for each of the
`27` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002741

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `54`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (symmetricEntry 3) (diagSkewEntry 3)) ≤ 54 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002741
