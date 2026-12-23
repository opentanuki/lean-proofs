import Catalogue.Support.Matrices

/-! The upper triangular times symmetric matrix multiplication: M000205 (Upper triangular times
symmetric matrix multiplication). It is the bilinear map of the library's
`structuredProduct .upper .symmetric`, with the coordinates of the two factors indexed by their
counts `n * (n + 1) / 2` and `n * (n + 1) / 2`, and
`upperTriangularTimesSymmetricMatrixMultiplication_apply` writes it as a product of matrices. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := US` of an upper triangular `n × n` matrix `U`, given by its entries `u_ij`
with `i ≤ j`, on and above the diagonal, in row-major order, and a symmetric `n × n` matrix `S`,
given by its entries `s_ij` with `i ≤ j`, on and above the diagonal, in row-major order, so that
`S_ij = S_ji = s_ij`: the entries `C_ik = ∑ j, U_ij S_jk` in row-major order. -/
def upperTriangularTimesSymmetricMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * n) → R) :=
  shapeProduct R .upper .symmetric n n n (MatrixShape.dim_upper n)
    (MatrixShape.dim_symmetric n)

/-- The map multiplies the matrix `U` with the coordinates `x` by the matrix `S` with the
coordinates `y`. -/
theorem upperTriangularTimesSymmetricMatrixMultiplication_apply (R : Type*)
    [CommRing R] (n : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * (n + 1) / 2) → R) :
    upperTriangularTimesSymmetricMatrixMultiplication R n x y =
      vecOfMatrix (upperOfCoords n x * symmetricOfCoords n y) := by
  rw [upperTriangularTimesSymmetricMatrixMultiplication, shapeProduct_apply,
    shapeMatrix_upper, shapeMatrix_symmetric]

/-- The coordinate tensor of the map is the library's `structuredProduct .upper .symmetric n n n`,
with its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_upperTriangularTimesSymmetricMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * (n + 1) / 2)))
        (Pi.basisFun R (Fin (n * n)))
        (upperTriangularTimesSymmetricMatrixMultiplication R n) =
      fun i j o => structuredProduct .upper .symmetric n n n
        (Fin.cast (MatrixShape.dim_upper n).symm i)
        (Fin.cast (MatrixShape.dim_symmetric n).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
