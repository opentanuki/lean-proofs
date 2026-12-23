import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies a symmetric matrix
by a dense matrix, of sizes `4 × 4` and `4 × 4`, with at most `128` additions, subtractions,
products, and scalar multiplications, one product and one addition or subtraction for each of the
`64` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002901

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `128`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (symmetricEntry 4) (denseEntry 4 4)) ≤ 128 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002901
