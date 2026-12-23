import Catalogue.Support.Matrices

/-! The upper triangular times diagonal-plus-skew matrix multiplication: M000207 (Upper triangular
times diagonal-plus-skew matrix multiplication). It is the bilinear map of the library's
`structuredProduct .upper .diagSkew`, with the coordinates of the two factors indexed by their
counts `n * (n + 1) / 2` and `n * (n + 1) / 2`, and
`upperTriangularTimesDiagonalPlusSkewMatrixMultiplication_apply` writes it as a product of matrices.
-/

namespace Catalogue

open OpenTanuki

/-- The product `C := UW` of an upper triangular `n × n` matrix `U`, given by its entries `u_ij`
with `i ≤ j`, on and above the diagonal, in row-major order, and a diagonal-plus-skew `n × n` matrix
`W`, given by its entries `w_ij` with `i ≤ j`, on and above the diagonal, in row-major order, so
that `W_ii = w_ii`, `W_ij = w_ij`, and `W_ji = -w_ij` for `i < j`: the entries
`C_ik = ∑ j, U_ij W_jk` in row-major order. -/
def upperTriangularTimesDiagonalPlusSkewMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * n) → R) :=
  shapeProduct R .upper .diagSkew n n n (MatrixShape.dim_upper n)
    (MatrixShape.dim_diagSkew n)

/-- The map multiplies the matrix `U` with the coordinates `x` by the matrix `W` with the
coordinates `y`. -/
theorem upperTriangularTimesDiagonalPlusSkewMatrixMultiplication_apply (R : Type*)
    [CommRing R] (n : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * (n + 1) / 2) → R) :
    upperTriangularTimesDiagonalPlusSkewMatrixMultiplication R n x y =
      vecOfMatrix (upperOfCoords n x * diagSkewOfCoords n y) := by
  rw [upperTriangularTimesDiagonalPlusSkewMatrixMultiplication, shapeProduct_apply,
    shapeMatrix_upper, shapeMatrix_diagSkew]

/-- The coordinate tensor of the map is the library's `structuredProduct .upper .diagSkew n n n`,
with its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_upperTriangularTimesDiagonalPlusSkewMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * (n + 1) / 2)))
        (Pi.basisFun R (Fin (n * n)))
        (upperTriangularTimesDiagonalPlusSkewMatrixMultiplication R n) =
      fun i j o => structuredProduct .upper .diagSkew n n n
        (Fin.cast (MatrixShape.dim_upper n).symm i)
        (Fin.cast (MatrixShape.dim_diagSkew n).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
