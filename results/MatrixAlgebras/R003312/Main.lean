import OpenTanuki.Catalogue.QuadraticTables

/-! Over every field of characteristic zero, the entries on and above the diagonal of AAᵀ for an
upper triangular 3 × 3 matrix A are computed by a quadratic algorithm with at most 10 products, one
for each product of two entries in the expansion. -/

namespace MatrixAlgebras.R003312

open OpenTanuki

/-- Over every field of characteristic zero, the Gram product of an upper triangular 3 × 3 matrix
has multiplicative complexity at most 10. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity (Quadratic.polynomial F (Quadratic.gramUpper 3)) ≤ 10 :=
  (Quadratic.multiplicativeComplexity_polynomial_le F _).trans (by decide +kernel)

end MatrixAlgebras.R003312
