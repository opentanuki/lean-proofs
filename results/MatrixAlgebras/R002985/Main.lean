import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies an upper triangular
matrix by a diagonal-plus-skew matrix, both of size `4 × 4`, with at most `80` additions,
subtractions, products, and scalar multiplications, one product and one addition or subtraction for
each of the `40` nonzero monomials of the product. -/

namespace MatrixAlgebras.R002985

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `80`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (upperEntry 4) (diagSkewEntry 4)) ≤ 80 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002985
