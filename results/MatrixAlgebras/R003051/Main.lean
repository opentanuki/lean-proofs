import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies a skew-symmetric
matrix with zero diagonal by a dense matrix, of sizes `4 × 4` and `4 × 4`, with at most `96`
additions, subtractions, products, and scalar multiplications, one product and one addition or
subtraction for each of the `48` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003051

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `96`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (skewEntry 4) (denseEntry 4 4)) ≤ 96 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003051
