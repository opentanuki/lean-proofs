import Catalogue.Support.Matrices

/-! The upper triangular times zero-diagonal skew-symmetric matrix multiplication: M000206 (Upper
triangular times zero-diagonal skew-symmetric matrix multiplication). It is the bilinear map of the
library's `structuredProduct .upper .skew`, with the coordinates of the two factors indexed by their
counts `n * (n + 1) / 2` and `n * (n - 1) / 2`, and
`upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication_apply` writes it as a product of
matrices. The record asks for `n ≥ 2`; the definition also covers `n = 1`, where the zero-diagonal
skew-symmetric factor is zero. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := UK` of an upper triangular `n × n` matrix `U`, given by its entries `u_ij`
with `i ≤ j`, on and above the diagonal, in row-major order, and a zero-diagonal skew-symmetric
`n × n` matrix `K`, given by its entries `κ_ij` with `i < j`, above the diagonal, in row-major
order, so that `K_ij = κ_ij`, `K_ji = -κ_ij`, and `K_ii = 0`: the entries `C_ik = ∑ j, U_ij K_jk` in
row-major order. -/
def upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * (n - 1) / 2) → R) →ₗ[R] (Fin (n * n) → R) :=
  shapeProduct R .upper .skew n n n (MatrixShape.dim_upper n)
    (MatrixShape.dim_skew n)

/-- The map multiplies the matrix `U` with the coordinates `x` by the matrix `K` with the
coordinates `y`. -/
theorem upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication_apply (R : Type*)
    [CommRing R] (n : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * (n - 1) / 2) → R) :
    upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication R n x y =
      vecOfMatrix (upperOfCoords n x * skewOfCoords n y) := by
  rw [upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication, shapeProduct_apply,
    shapeMatrix_upper, shapeMatrix_skew]

/-- The coordinate tensor of the map is the library's `structuredProduct .upper .skew n n n`, with
its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * (n - 1) / 2)))
        (Pi.basisFun R (Fin (n * n)))
        (upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication R n) =
      fun i j o => structuredProduct .upper .skew n n n
        (Fin.cast (MatrixShape.dim_upper n).symm i)
        (Fin.cast (MatrixShape.dim_skew n).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
