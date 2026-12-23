import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies two skew-symmetric
matrices with zero diagonal, both of size `4 × 4`, with at most `72` additions, subtractions,
products, and scalar multiplications, one product and one addition or subtraction for each of the
`36` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003081

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `72`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (skewEntry 4) (skewEntry 4)) ≤ 72 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003081
