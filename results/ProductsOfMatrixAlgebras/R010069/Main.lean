import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ProductsOfMatrixAlgebras

/-! Over every commutative ring with the strong rank condition, the multiplication of the product
`R^a × M_2(R)^b` of scalar and two by two matrix algebras has tensor rank at most `(a + 4b)^2`, the
square of the dimension. -/

namespace ProductsOfMatrixAlgebras.R010069

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the multiplication of
`R^a × M_2(R)^b` has tensor rank at most `(a + 4 * b) ^ 2`. -/
theorem main (a b : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (multiplicationInProductsOfScalarAnd2x2MatrixAlgebras a b R) ≤ (a + 4 * b) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R)
    (A := ProductsOfMatrixAlgebras (a + b) (scalarAndTwoByTwoSizes a b) R)
  rw [finrank_eq_of_basis (ProductsOfMatrixAlgebras.basis (a + b) (scalarAndTwoByTwoSizes a b) R),
    sum_scalarAndTwoByTwoSizes] at h
  exact h.trans_eq (sq _).symm

end ProductsOfMatrixAlgebras.R010069
