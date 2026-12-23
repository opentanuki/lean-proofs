import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies an upper triangular
matrix by a lower triangular matrix, both of size `2 × 2`, with at most `10` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `5` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002639

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `10`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (upperEntry 2) (lowerEntry 2)) ≤ 10 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002639
