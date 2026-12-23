import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies an upper triangular
matrix by a lower triangular matrix, both of size `3 × 3`, with at most `28` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `14` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002807

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `28`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (upperEntry 3) (lowerEntry 3)) ≤ 28 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002807
