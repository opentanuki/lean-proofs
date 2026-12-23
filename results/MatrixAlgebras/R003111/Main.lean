import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies a symmetric matrix
by a dense matrix, of sizes `5 × 5` and `5 × 5`, with at most `250` additions, subtractions,
products, and scalar multiplications, one product and one addition or subtraction for each of the
`125` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003111

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `250`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (symmetricEntry 5) (denseEntry 5 5)) ≤ 250 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003111
