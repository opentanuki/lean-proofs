import Catalogue.Maps.DiagonalPlusSkewTimesDenseMatrixMultiplication
import Catalogue.Maps.SymmetricTimesDenseMatrixMultiplication
import Catalogue.Maps.ProductOfTwoDiagonalPlusSkewMatrices
import Catalogue.Maps.ProductOfTwoSymmetricMatrices
import Catalogue.Maps.SymmetricTimesDiagonalPlusSkewMatrixMultiplication
import Catalogue.Maps.UpperTriangularTimesDiagonalPlusSkewMatrixMultiplication
import Catalogue.Maps.UpperTriangularTimesSymmetricMatrixMultiplication
import Catalogue.Maps.GramProductOfADiagonalPlusSkewMatrix
import Catalogue.Maps.GramProductOfASymmetricMatrix
import Catalogue.Maps.MatrixPermanent
import Catalogue.MatrixAlgebras

/-! Over every commutative ring of characteristic `2`, where `-1 = 1`, the diagonal-plus-skew matrix
with given coordinates is the symmetric matrix with the same coordinates, since the two differ only
in the signs of their entries below the diagonal. Products and Gram products of diagonal-plus-skew
matrices are therefore the corresponding products of symmetric matrices. In the same way the
determinant of the matrix of variables is its permanent, since the signs of the terms of the
determinant all equal `1`. -/

namespace StructuredMatrixProducts.R013529

open OpenTanuki Catalogue MvPolynomial

section

/-- Let `A` be a commutative ring of characteristic `2`. Then the diagonal-plus-skew `n × n` matrix
and the symmetric `n × n` matrix with the same coordinates are equal, since `-a = a` for every
`a ∈ A`. -/
theorem diagSkew_eq_symmetric {A : Type*} [CommRing A] [CharP A 2] (n : ℕ) (x : Fin (n * (n + 1) / 2) → A) :
    diagSkewOfCoords n x = symmetricOfCoords n x := by
  ext i j
  simp only [diagSkewOfCoords, symmetricOfCoords, Matrix.of_apply]
  split_ifs <;> simp [CharTwo.neg_eq]

/-- Let `R` be a commutative ring of characteristic `2`. Then the product of a diagonal-plus-skew
`n × n` matrix and a dense `n × p` matrix with given coordinates is the product of the symmetric
matrix with the same coordinates and the dense matrix. -/
theorem coords_G01 (R : Type*) [CommRing R] [CharP R 2] (n p : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * p) → R) :
    diagonalPlusSkewTimesDenseMatrixMultiplication R n p x y =
      symmetricTimesDenseMatrixMultiplication R n p x y := by
  simp only [diagonalPlusSkewTimesDenseMatrixMultiplication, symmetricTimesDenseMatrixMultiplication,
    shapeProduct_apply, shapeMatrix_diagSkew, shapeMatrix_symmetric, diagSkew_eq_symmetric]

/-- Let `R` be a commutative ring of characteristic `2`. Then the product of two diagonal-plus-skew
`n × n` matrices with given coordinates is the product of the symmetric matrices with the same
coordinates. -/
theorem coords_G02 (R : Type*) [CommRing R] [CharP R 2] (n : ℕ) (x y : Fin (n * (n + 1) / 2) → R) :
    productOfTwoDiagonalPlusSkewMatrices R n x y = productOfTwoSymmetricMatrices R n x y := by
  simp only [productOfTwoDiagonalPlusSkewMatrices, productOfTwoSymmetricMatrices, shapeProduct_apply,
    shapeMatrix_diagSkew, shapeMatrix_symmetric, diagSkew_eq_symmetric]

/-- Let `R` be a commutative ring of characteristic `2`. Then the product of a symmetric and a
diagonal-plus-skew `n × n` matrix with given coordinates is the product of the two symmetric
matrices with the same coordinates. -/
theorem coords_G03 (R : Type*) [CommRing R] [CharP R 2] (n : ℕ) (x y : Fin (n * (n + 1) / 2) → R) :
    symmetricTimesDiagonalPlusSkewMatrixMultiplication R n x y =
      productOfTwoSymmetricMatrices R n x y := by
  simp only [symmetricTimesDiagonalPlusSkewMatrixMultiplication, productOfTwoSymmetricMatrices,
    shapeProduct_apply, shapeMatrix_diagSkew, shapeMatrix_symmetric, diagSkew_eq_symmetric]

/-- Let `R` be a commutative ring of characteristic `2`. Then the product of an upper triangular and
a diagonal-plus-skew `n × n` matrix with given coordinates is the product of the upper triangular
matrix and the symmetric matrix with the same coordinates. -/
theorem coords_G04 (R : Type*) [CommRing R] [CharP R 2] (n : ℕ) (x y : Fin (n * (n + 1) / 2) → R) :
    upperTriangularTimesDiagonalPlusSkewMatrixMultiplication R n x y =
      upperTriangularTimesSymmetricMatrixMultiplication R n x y := by
  simp only [upperTriangularTimesDiagonalPlusSkewMatrixMultiplication,
    upperTriangularTimesSymmetricMatrixMultiplication, shapeProduct_apply, shapeMatrix_diagSkew,
    shapeMatrix_symmetric, diagSkew_eq_symmetric]

/-- Let `R` be a commutative ring of characteristic `2`. Then the Gram product of a
diagonal-plus-skew `n × n` matrix and that of a symmetric `n × n` matrix are the same polynomials of
the coordinates. -/
theorem coords_G05 (R : Type*) [CommRing R] [CharP R 2] (n : ℕ) :
    gramProductOfADiagonalPlusSkewMatrix R n = gramProductOfASymmetricMatrix R n := by
  simp only [gramProductOfADiagonalPlusSkewMatrix, gramProductOfASymmetricMatrix, diagSkew_eq_symmetric]

/-- Let `R` be a commutative ring of characteristic `2`. Then the permanent and the determinant of
the `n × n` matrix of variables are the same polynomial. -/
theorem coords_G06 (n : ℕ) (R : Type*) [CommRing R] [CharP R 2] :
    matrixPermanent n R = matrixDeterminant n R := by
  funext o
  simp only [matrixPermanent, matrixDeterminant, Matrix.permanent, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]

/-- Let `R` be a commutative ring of characteristic `2`. Then the product of a diagonal-plus-skew
`n × n` matrix and a dense `n × p` matrix with given coordinates is the product of the symmetric
matrix with the same coordinates and the dense matrix. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (n p : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * p) → R) :
    diagonalPlusSkewTimesDenseMatrixMultiplication R n p x y =
      symmetricTimesDenseMatrixMultiplication R n p x y :=
  coords_G01 R n p x y

end

end StructuredMatrixProducts.R013529
