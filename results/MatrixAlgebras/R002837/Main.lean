import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies an upper triangular
matrix by a skew-symmetric matrix with zero diagonal, both of size `3 × 3`, with at most `24`
additions, subtractions, products, and scalar multiplications, one product and one addition or
subtraction for each of the `12` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002837

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `24`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (upperEntry 3) (skewEntry 3)) ≤ 24 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002837
