import Catalogue.Support.Matrices

/-! The symmetric times zero-diagonal skew-symmetric matrix multiplication: M000209 (Symmetric times
zero-diagonal skew-symmetric matrix multiplication). It is the bilinear map of the library's
`structuredProduct .symmetric .skew`, with the coordinates of the two factors indexed by their
counts `n * (n + 1) / 2` and `n * (n - 1) / 2`, and
`symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication_apply` writes it as a product of
matrices. The record asks for `n ≥ 2`; the definition also covers `n = 1`, where the zero-diagonal
skew-symmetric factor is zero. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := SK` of a symmetric `n × n` matrix `S`, given by its entries `s_ij` with
`i ≤ j`, on and above the diagonal, in row-major order, so that `S_ij = S_ji = s_ij`, and a
zero-diagonal skew-symmetric `n × n` matrix `K`, given by its entries `κ_ij` with `i < j`, above the
diagonal, in row-major order, so that `K_ij = κ_ij`, `K_ji = -κ_ij`, and `K_ii = 0`: the entries
`C_ik = ∑ j, S_ij K_jk` in row-major order. -/
def symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * (n - 1) / 2) → R) →ₗ[R] (Fin (n * n) → R) :=
  shapeProduct R .symmetric .skew n n n (MatrixShape.dim_symmetric n)
    (MatrixShape.dim_skew n)

/-- The map multiplies the matrix `S` with the coordinates `x` by the matrix `K` with the
coordinates `y`. -/
theorem symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication_apply (R : Type*)
    [CommRing R] (n : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * (n - 1) / 2) → R) :
    symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication R n x y =
      vecOfMatrix (symmetricOfCoords n x * skewOfCoords n y) := by
  rw [symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication, shapeProduct_apply,
    shapeMatrix_symmetric, shapeMatrix_skew]

/-- The coordinate tensor of the map is the library's `structuredProduct .symmetric .skew n n n`,
with its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * (n - 1) / 2)))
        (Pi.basisFun R (Fin (n * n)))
        (symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication R n) =
      fun i j o => structuredProduct .symmetric .skew n n n
        (Fin.cast (MatrixShape.dim_symmetric n).symm i)
        (Fin.cast (MatrixShape.dim_skew n).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
