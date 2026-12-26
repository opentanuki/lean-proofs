import StructuredMatrixProducts.R013529.Main

/-! Over every commutative ring of characteristic `2`, the product of two diagonal-plus-skew
matrices agrees with the product of two symmetric matrices, so result R002750 for the latter holds
for the former as well. -/

namespace StructuredMatrixProducts.R013560

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then the product of two diagonal-plus-skew
`n × n` matrices with given coordinates is the product of the symmetric matrices with the same
coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (n : ℕ) (x y : Fin (n * (n + 1) / 2) → R) :
    productOfTwoDiagonalPlusSkewMatrices R n x y = productOfTwoSymmetricMatrices R n x y :=
  StructuredMatrixProducts.R013529.coords_G02 R n x y

end StructuredMatrixProducts.R013560
