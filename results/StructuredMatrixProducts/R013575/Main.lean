import StructuredMatrixProducts.R013529.Main

/-! Over every commutative ring of characteristic `2`, symmetric times diagonal-plus-skew matrix
multiplication agrees with the product of two symmetric matrices, so result R002582 for the latter
holds for the former as well. -/

namespace StructuredMatrixProducts.R013575

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then the product of a symmetric and a
diagonal-plus-skew `n × n` matrix with given coordinates is the product of the two symmetric
matrices with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (n : ℕ) (x y : Fin (n * (n + 1) / 2) → R) :
    symmetricTimesDiagonalPlusSkewMatrixMultiplication R n x y =
      productOfTwoSymmetricMatrices R n x y :=
  StructuredMatrixProducts.R013529.coords_G03 R n x y

end StructuredMatrixProducts.R013575
