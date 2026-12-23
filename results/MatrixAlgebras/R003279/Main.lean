import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies two skew-symmetric
matrices with zero diagonal, both of size `5 × 5`, with at most `160` additions, subtractions,
products, and scalar multiplications, one product and one addition or subtraction for each of the
`80` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003279

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `160`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (skewEntry 5) (skewEntry 5)) ≤ 160 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003279
