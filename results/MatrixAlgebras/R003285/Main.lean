import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with two elements, a straight-line program multiplies two skew-symmetric matrices
with zero diagonal, both of size `5 × 5`, with at most `160` additions, subtractions, products, and
scalar multiplications, one product and one addition or subtraction for each of the `80` nonzero
monomials of the product. -/

namespace MatrixAlgebras.R003285

open OpenTanuki StraightLine

/-- Over the field with two elements, the total complexity of this product of structured matrices is
at most `160`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 2)) (skewEntry 5) (skewEntry 5)) ≤ 160 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003285
