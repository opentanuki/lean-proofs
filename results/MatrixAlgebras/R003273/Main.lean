import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a skew-symmetric matrix
with zero diagonal by a dense matrix, of sizes `5 × 5` and `5 × 5`, with at most `200` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `100` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003273

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `200`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (skewEntry 5) (denseEntry 5 5)) ≤ 200 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003273
