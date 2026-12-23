import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies a skew-symmetric
matrix with zero diagonal by a dense matrix, of sizes `2 × 2` and `2 × 2`, with at most `8`
additions, subtractions, products, and scalar multiplications, one product and one addition or
subtraction for each of the `4` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002667

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `8`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (skewEntry 2) (denseEntry 2 2)) ≤ 8 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002667
