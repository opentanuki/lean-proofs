import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a symmetric matrix by a
skew-symmetric matrix with zero diagonal, both of size `2 × 2`, with at most `8` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `4` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002603

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `8`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (symmetricEntry 2) (skewEntry 2)) ≤ 8 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002603
