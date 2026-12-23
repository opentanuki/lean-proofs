import Catalogue.Support.Matrices

/-! The zero-diagonal skew-symmetric times dense matrix multiplication: M000202 (Zero-diagonal
skew-symmetric times dense matrix multiplication). It is the bilinear map of the library's
`structuredProduct .skew .dense`, with the coordinates of the two factors indexed by their counts
`n * (n - 1) / 2` and `n * p`, and `zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication_apply`
writes it as a product of matrices. The record asks for `n ≥ 2`; the definition also covers `n = 1`,
where the zero-diagonal skew-symmetric factor is zero. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := KB` of a zero-diagonal skew-symmetric `n × n` matrix `K`, given by its entries
`κ_ij` with `i < j`, above the diagonal, in row-major order, so that `K_ij = κ_ij`, `K_ji = -κ_ij`,
and `K_ii = 0`, and a dense `n × p` matrix `B`, given by its entries `b_jk` in row-major order: the
entries `C_ik = ∑ j, K_ij B_jk` in row-major order. -/
def zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication (R : Type*)
    [CommRing R] (n p : ℕ) :
    (Fin (n * (n - 1) / 2) → R) →ₗ[R] (Fin (n * p) → R) →ₗ[R] (Fin (n * p) → R) :=
  shapeProduct R .skew .dense n n p (MatrixShape.dim_skew n)
    (MatrixShape.dim_dense n p)

/-- The map multiplies the matrix `K` with the coordinates `x` by the matrix `B` with the
coordinates `y`. -/
theorem zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication_apply (R : Type*)
    [CommRing R] (n p : ℕ) (x : Fin (n * (n - 1) / 2) → R) (y : Fin (n * p) → R) :
    zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication R n p x y =
      vecOfMatrix (skewOfCoords n x * denseOfCoords n p y) := by
  rw [zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication, shapeProduct_apply,
    shapeMatrix_skew, shapeMatrix_dense]

/-- The coordinate tensor of the map is the library's `structuredProduct .skew .dense n n p`, with
its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication (R : Type*)
    [CommRing R] (n p : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n - 1) / 2))) (Pi.basisFun R (Fin (n * p)))
        (Pi.basisFun R (Fin (n * p)))
        (zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication R n p) =
      fun i j o => structuredProduct .skew .dense n n p
        (Fin.cast (MatrixShape.dim_skew n).symm i)
        (Fin.cast (MatrixShape.dim_dense n p).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
