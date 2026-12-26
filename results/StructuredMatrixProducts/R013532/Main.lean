import StructuredMatrixProducts.R013529.Main

/-! Over every commutative ring of characteristic `2`, diagonal-plus-skew times dense matrix
multiplication agrees with symmetric times dense matrix multiplication, so result R002572 for the
latter holds for the former as well. -/

namespace StructuredMatrixProducts.R013532

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then the product of a diagonal-plus-skew
`n × n` matrix and a dense `n × p` matrix with given coordinates is the product of the symmetric
matrix with the same coordinates and the dense matrix. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (n p : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * p) → R) :
    diagonalPlusSkewTimesDenseMatrixMultiplication R n p x y =
      symmetricTimesDenseMatrixMultiplication R n p x y :=
  StructuredMatrixProducts.R013529.coords_G01 R n p x y

end StructuredMatrixProducts.R013532
