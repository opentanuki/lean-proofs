import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies a skew-symmetric
matrix with zero diagonal by a dense matrix, of sizes `3 × 3` and `3 × 3`, with at most `36`
additions, subtractions, products, and scalar multiplications, one product and one addition or
subtraction for each of the `18` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002853

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `36`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (skewEntry 3) (denseEntry 3 3)) ≤ 36 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002853
