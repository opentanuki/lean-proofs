import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies an upper triangular
matrix by a symmetric matrix, both of size `5 × 5`, with at most `150` additions, subtractions,
products, and scalar multiplications, one product and one addition or subtraction for each of the
`75` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003225

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `150`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (upperEntry 5) (symmetricEntry 5)) ≤ 150 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003225
