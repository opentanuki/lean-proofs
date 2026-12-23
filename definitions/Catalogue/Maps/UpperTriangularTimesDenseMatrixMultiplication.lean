import Catalogue.Support.Matrices

/-! The upper triangular times dense matrix multiplication: M000200 (Upper triangular times dense
matrix multiplication). It is the bilinear map of the library's `structuredProduct .upper .dense`,
with the coordinates of the two factors indexed by their counts `n * (n + 1) / 2` and `n * p`, and
`upperTriangularTimesDenseMatrixMultiplication_apply` writes it as a product of matrices. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := UB` of an upper triangular `n × n` matrix `U`, given by its entries `u_ij`
with `i ≤ j`, on and above the diagonal, in row-major order, and a dense `n × p` matrix `B`, given
by its entries `b_jk` in row-major order: the entries `C_ik = ∑ j, U_ij B_jk` in row-major order. -/
def upperTriangularTimesDenseMatrixMultiplication (R : Type*)
    [CommRing R] (n p : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * p) → R) →ₗ[R] (Fin (n * p) → R) :=
  shapeProduct R .upper .dense n n p (MatrixShape.dim_upper n)
    (MatrixShape.dim_dense n p)

/-- The map multiplies the matrix `U` with the coordinates `x` by the matrix `B` with the
coordinates `y`. -/
theorem upperTriangularTimesDenseMatrixMultiplication_apply (R : Type*)
    [CommRing R] (n p : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * p) → R) :
    upperTriangularTimesDenseMatrixMultiplication R n p x y =
      vecOfMatrix (upperOfCoords n x * denseOfCoords n p y) := by
  rw [upperTriangularTimesDenseMatrixMultiplication, shapeProduct_apply,
    shapeMatrix_upper, shapeMatrix_dense]

/-- The coordinate tensor of the map is the library's `structuredProduct .upper .dense n n p`, with
its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_upperTriangularTimesDenseMatrixMultiplication (R : Type*)
    [CommRing R] (n p : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * p)))
        (Pi.basisFun R (Fin (n * p)))
        (upperTriangularTimesDenseMatrixMultiplication R n p) =
      fun i j o => structuredProduct .upper .dense n n p
        (Fin.cast (MatrixShape.dim_upper n).symm i)
        (Fin.cast (MatrixShape.dim_dense n p).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
