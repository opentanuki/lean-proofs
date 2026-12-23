import OpenTanuki.Catalogue.QuadraticTables

/-! Over every field of characteristic zero, the entries on and above the diagonal of AAᵀ for a
dense 2 × 2 matrix A are computed by a quadratic algorithm with at most 6 products, one for each
product of two entries in the expansion. -/

namespace MatrixAlgebras.R003292

open OpenTanuki

/-- Over every field of characteristic zero, the Gram product of a dense 2 × 2 matrix has
multiplicative complexity at most 6. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity (Quadratic.polynomial F (Quadratic.gramDense 2 2)) ≤ 6 :=
  (Quadratic.multiplicativeComplexity_polynomial_le F _).trans (by decide +kernel)

end MatrixAlgebras.R003292
