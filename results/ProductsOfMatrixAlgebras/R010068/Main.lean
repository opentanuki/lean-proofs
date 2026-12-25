import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ProductsOfMatrixAlgebras

/-! Over every field, the multiplication of the product `R^a × M_2(R)^b` of scalar and two by two
matrix algebras has tensor rank at least `a + 4b`. The algebra is associative with an identity and
has dimension `a + 4b`, so the values of its product span it. -/

namespace ProductsOfMatrixAlgebras.R010068

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the multiplication of `F^a × M_2(F)^b` has tensor rank at least
`a + 4 * b`. -/
theorem main (a b : ℕ) (F : Type*) [Field F] :
    a + 4 * b ≤ bilinearRank (multiplicationInProductsOfScalarAnd2x2MatrixAlgebras a b F) := by
  have h := finrank_le_algebraRank F
    (ProductsOfMatrixAlgebras (a + b) (scalarAndTwoByTwoSizes a b) F)
  rw [finrank_eq_of_basis (ProductsOfMatrixAlgebras.basis (a + b) (scalarAndTwoByTwoSizes a b) F),
    sum_scalarAndTwoByTwoSizes] at h
  exact h

end ProductsOfMatrixAlgebras.R010068
