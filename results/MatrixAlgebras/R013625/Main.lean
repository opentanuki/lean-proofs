import StructuredMatrixProducts.R013529.Main

/-! Over every commutative ring of characteristic `2`, the matrix permanent agrees with the matrix
determinant, so result R012905 for the latter holds for the former as well. -/

namespace MatrixAlgebras.R013625

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then the permanent and the determinant of
the `n × n` matrix of variables are the same polynomial. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [CharP R 2] :
    matrixPermanent n R = matrixDeterminant n R :=
  StructuredMatrixProducts.R013529.coords_G06 n R

end MatrixAlgebras.R013625
