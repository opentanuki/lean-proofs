import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies a symmetric matrix
by a skew-symmetric matrix with zero diagonal, both of size `4 × 4`, with at most `96` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `48` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002949

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `96`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (symmetricEntry 4) (skewEntry 4)) ≤ 96 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002949
