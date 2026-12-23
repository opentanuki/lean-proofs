import OpenTanuki.Catalogue.QuadraticTables
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the entries on and above the diagonal of AAᵀ for a dense 2 × 2
matrix A are computed by a quadratic algorithm with at most 6 products, one for each product of two
entries in the expansion. -/

namespace MatrixAlgebras.R003293

open OpenTanuki

/-- Over the field with two elements, the Gram product of a dense 2 × 2 matrix has multiplicative
complexity at most 6. -/
theorem main :
    StraightLine.multiplicativeComplexity (Quadratic.polynomial (ZMod 2) (Quadratic.gramDense 2 2)) ≤ 6 :=
  (Quadratic.multiplicativeComplexity_polynomial_le (ZMod 2) _).trans (by decide +kernel)

end MatrixAlgebras.R003293
