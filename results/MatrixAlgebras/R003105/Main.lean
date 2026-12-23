import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies two diagonal-plus-skew
matrices, both of size `5 × 5`, with at most `250` additions, subtractions, products, and scalar
multiplications, one product and one addition or subtraction for each of the `125` nonzero monomials
of the product. -/

namespace MatrixAlgebras.R003105

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `250`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (diagSkewEntry 5) (diagSkewEntry 5)) ≤ 250 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003105
