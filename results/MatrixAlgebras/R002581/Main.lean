import OpenTanuki.Catalogue.StructuredMatrices

/-! Over every field of characteristic zero, a straight-line program multiplies two symmetric
matrices, both of size `2 × 2`, with at most `16` additions, subtractions, products, and scalar
multiplications, one product and one addition or subtraction for each of the `8` nonzero monomials
of the product. -/

namespace MatrixAlgebras.R002581

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of this product of structured
matrices is at most `16`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (structuredMul (F := F) (symmetricEntry 2) (symmetricEntry 2)) ≤ 16 :=
  totalComplexity_structuredMul_le _ _ _ (by decide)

end MatrixAlgebras.R002581
