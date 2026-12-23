import Catalogue.Support.Matrices

/-! The diagonal-plus-skew times dense matrix multiplication: M000203 (Diagonal-plus-skew times
dense matrix multiplication). It is the bilinear map of the library's
`structuredProduct .diagSkew .dense`, with the coordinates of the two factors indexed by their
counts `n * (n + 1) / 2` and `n * p`, and `diagonalPlusSkewTimesDenseMatrixMultiplication_apply`
writes it as a product of matrices. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := WB` of a diagonal-plus-skew `n × n` matrix `W`, given by its entries `w_ij`
with `i ≤ j`, on and above the diagonal, in row-major order, so that `W_ii = w_ii`, `W_ij = w_ij`,
and `W_ji = -w_ij` for `i < j`, and a dense `n × p` matrix `B`, given by its entries `b_jk` in
row-major order: the entries `C_ik = ∑ j, W_ij B_jk` in row-major order. -/
def diagonalPlusSkewTimesDenseMatrixMultiplication (R : Type*)
    [CommRing R] (n p : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * p) → R) →ₗ[R] (Fin (n * p) → R) :=
  shapeProduct R .diagSkew .dense n n p (MatrixShape.dim_diagSkew n)
    (MatrixShape.dim_dense n p)

/-- The map multiplies the matrix `W` with the coordinates `x` by the matrix `B` with the
coordinates `y`. -/
theorem diagonalPlusSkewTimesDenseMatrixMultiplication_apply (R : Type*)
    [CommRing R] (n p : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * p) → R) :
    diagonalPlusSkewTimesDenseMatrixMultiplication R n p x y =
      vecOfMatrix (diagSkewOfCoords n x * denseOfCoords n p y) := by
  rw [diagonalPlusSkewTimesDenseMatrixMultiplication, shapeProduct_apply,
    shapeMatrix_diagSkew, shapeMatrix_dense]

/-- The coordinate tensor of the map is the library's `structuredProduct .diagSkew .dense n n p`,
with its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_diagonalPlusSkewTimesDenseMatrixMultiplication (R : Type*)
    [CommRing R] (n p : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * p)))
        (Pi.basisFun R (Fin (n * p)))
        (diagonalPlusSkewTimesDenseMatrixMultiplication R n p) =
      fun i j o => structuredProduct .diagSkew .dense n n p
        (Fin.cast (MatrixShape.dim_diagSkew n).symm i)
        (Fin.cast (MatrixShape.dim_dense n p).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
