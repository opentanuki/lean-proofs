import OpenTanuki.Catalogue.StructuredMatrices
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies an upper triangular
matrix by a skew-symmetric matrix with zero diagonal, both of size `4 × 4`, with at most `60`
additions, subtractions, products, and scalar multiplications, one product and one addition or
subtraction for each of the `30` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003045

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of this product of structured matrices
is at most `60`. -/
theorem main :
    totalComplexity (structuredMul (F := (ZMod 3)) (upperEntry 4) (skewEntry 4)) ≤ 60 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003045
