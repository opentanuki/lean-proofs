import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies two symmetric matrices,
both of size `2 × 2`, with at most `16` additions, subtractions, products, and scalar
multiplications, one product and one addition or subtraction for each of the `8` nonzero monomials
of the product. -/

namespace MatrixAlgebras.R002591

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `16`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (symmetricEntry 2) (symmetricEntry 2)) ≤ 16 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002591
