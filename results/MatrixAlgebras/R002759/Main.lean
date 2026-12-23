import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies a symmetric matrix
by a skew-symmetric matrix with zero diagonal, both of size `3 × 3`, with at most `36` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `18` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002759

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `36`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (symmetricEntry 3) (skewEntry 3)) ≤ 36 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002759
