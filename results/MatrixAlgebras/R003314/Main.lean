import OpenTanuki.Catalogue.QuadraticTables
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the entries on and above the diagonal of AAᵀ for an upper
triangular 3 × 3 matrix A are computed by a quadratic algorithm with at most 10 products, one for
each product of two entries in the expansion. -/

namespace MatrixAlgebras.R003314

open OpenTanuki

/-- Over the field with three elements, the Gram product of an upper triangular 3 × 3 matrix has
multiplicative complexity at most 10. -/
theorem main :
    StraightLine.multiplicativeComplexity (Quadratic.polynomial (ZMod 3) (Quadratic.gramUpper 3)) ≤ 10 :=
  (Quadratic.multiplicativeComplexity_polynomial_le (ZMod 3) _).trans (by decide +kernel)

end MatrixAlgebras.R003314
