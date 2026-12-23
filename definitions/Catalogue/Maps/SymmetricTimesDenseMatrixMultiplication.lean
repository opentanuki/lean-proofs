import Catalogue.Support.Matrices

/-! The symmetric times dense matrix multiplication: M000201 (Symmetric times dense matrix
multiplication). It is the bilinear map of the library's `structuredProduct .symmetric .dense`, with
the coordinates of the two factors indexed by their counts `n * (n + 1) / 2` and `n * p`, and
`symmetricTimesDenseMatrixMultiplication_apply` writes it as a product of matrices. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := SB` of a symmetric `n × n` matrix `S`, given by its entries `s_ij` with
`i ≤ j`, on and above the diagonal, in row-major order, so that `S_ij = S_ji = s_ij`, and a dense
`n × p` matrix `B`, given by its entries `b_jk` in row-major order: the entries
`C_ik = ∑ j, S_ij B_jk` in row-major order. -/
def symmetricTimesDenseMatrixMultiplication (R : Type*)
    [CommRing R] (n p : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * p) → R) →ₗ[R] (Fin (n * p) → R) :=
  shapeProduct R .symmetric .dense n n p (MatrixShape.dim_symmetric n)
    (MatrixShape.dim_dense n p)

/-- The map multiplies the matrix `S` with the coordinates `x` by the matrix `B` with the
coordinates `y`. -/
theorem symmetricTimesDenseMatrixMultiplication_apply (R : Type*)
    [CommRing R] (n p : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * p) → R) :
    symmetricTimesDenseMatrixMultiplication R n p x y =
      vecOfMatrix (symmetricOfCoords n x * denseOfCoords n p y) := by
  rw [symmetricTimesDenseMatrixMultiplication, shapeProduct_apply,
    shapeMatrix_symmetric, shapeMatrix_dense]

/-- The coordinate tensor of the map is the library's `structuredProduct .symmetric .dense n n p`,
with its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_symmetricTimesDenseMatrixMultiplication (R : Type*)
    [CommRing R] (n p : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * p)))
        (Pi.basisFun R (Fin (n * p)))
        (symmetricTimesDenseMatrixMultiplication R n p) =
      fun i j o => structuredProduct .symmetric .dense n n p
        (Fin.cast (MatrixShape.dim_symmetric n).symm i)
        (Fin.cast (MatrixShape.dim_dense n p).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
