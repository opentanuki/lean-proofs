import StructuredMatrixProducts.R013529.Main

/-! Over every commutative ring of characteristic `2`, the Gram product of a diagonal-plus-skew
matrix agrees with the Gram product of a symmetric matrix, so result R003310 for the latter holds
for the former as well. -/

namespace StructuredMatrixProducts.R013620

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then the Gram product of a
diagonal-plus-skew `n × n` matrix and that of a symmetric `n × n` matrix are the same polynomials of
the coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (n : ℕ) :
    gramProductOfADiagonalPlusSkewMatrix R n = gramProductOfASymmetricMatrix R n :=
  StructuredMatrixProducts.R013529.coords_G05 R n

end StructuredMatrixProducts.R013620
