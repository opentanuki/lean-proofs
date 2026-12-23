import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies two skew-symmetric
matrices with zero diagonal, both of size `4 × 4`, with at most `72` additions, subtractions,
products, and scalar multiplications, one product and one addition or subtraction for each of the
`36` nonzero monomials of the product. -/

namespace MatrixAlgebras.R003069

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `72`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (skewEntry 4) (skewEntry 4)) ≤ 72 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R003069
