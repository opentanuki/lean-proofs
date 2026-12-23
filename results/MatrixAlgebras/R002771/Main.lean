import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a symmetric matrix by a
skew-symmetric matrix with zero diagonal, both of size `3 × 3`, with at most `36` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `18` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002771

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `36`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (symmetricEntry 3) (skewEntry 3)) ≤ 36 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002771
