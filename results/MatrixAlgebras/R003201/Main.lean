import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies an upper triangular
matrix by a diagonal-plus-skew matrix, both of size `5 × 5`, with at most `150` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `75` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003201

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `150`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (upperEntry 5) (diagSkewEntry 5)) ≤ 150 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003201
