import StructuredMatrixProducts.R013529.Main

/-! Over every commutative ring of characteristic `2`, upper triangular times diagonal-plus-skew
matrix multiplication agrees with upper triangular times symmetric matrix multiplication, so result
R003019 for the latter holds for the former as well. -/

namespace StructuredMatrixProducts.R013611

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then the product of an upper triangular and
a diagonal-plus-skew `n × n` matrix with given coordinates is the product of the upper triangular
matrix and the symmetric matrix with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (n : ℕ) (x y : Fin (n * (n + 1) / 2) → R) :
    upperTriangularTimesDiagonalPlusSkewMatrixMultiplication R n x y =
      upperTriangularTimesSymmetricMatrixMultiplication R n x y :=
  StructuredMatrixProducts.R013529.coords_G04 R n x y

end StructuredMatrixProducts.R013611
