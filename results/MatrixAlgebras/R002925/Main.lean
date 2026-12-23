import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a symmetric matrix by a
diagonal-plus-skew matrix, both of size `4 × 4`, with at most `128` additions, subtractions,
products, and scalar multiplications, one product and one addition or subtraction for each of the
`64` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002925

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `128`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (symmetricEntry 4) (diagSkewEntry 4)) ≤ 128 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002925
