import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies an upper triangular
matrix by a dense matrix, of sizes `4 × 4` and `4 × 4`, with at most `80` additions, subtractions,
products, and scalar multiplications, one product and one addition or subtraction for each of the
`40` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002979

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `80`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (upperEntry 4) (denseEntry 4 4)) ≤ 80 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002979
