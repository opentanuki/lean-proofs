import Catalogue.Support.Matrices

/-! The upper triangular times lower triangular matrix multiplication: M000204 (Upper triangular
times lower triangular matrix multiplication). It is the bilinear map of the library's
`structuredProduct .upper .lower`, with the coordinates of the two factors indexed by their counts
`n * (n + 1) / 2` and `n * (n + 1) / 2`, and
`upperTriangularTimesLowerTriangularMatrixMultiplication_apply` writes it as a product of matrices.
-/

namespace Catalogue

open OpenTanuki

/-- The product `C := UL` of an upper triangular `n × n` matrix `U`, given by its entries `u_ij`
with `i ≤ j`, on and above the diagonal, in row-major order, and a lower triangular `n × n` matrix
`L`, given by its entries `l_ij` with `j ≤ i`, on and below the diagonal, in row-major order: the
entries `C_ik = ∑ j, U_ij L_jk` in row-major order. -/
def upperTriangularTimesLowerTriangularMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * n) → R) :=
  shapeProduct R .upper .lower n n n (MatrixShape.dim_upper n)
    (MatrixShape.dim_lower n)

/-- The map multiplies the matrix `U` with the coordinates `x` by the matrix `L` with the
coordinates `y`. -/
theorem upperTriangularTimesLowerTriangularMatrixMultiplication_apply (R : Type*)
    [CommRing R] (n : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * (n + 1) / 2) → R) :
    upperTriangularTimesLowerTriangularMatrixMultiplication R n x y =
      vecOfMatrix (upperOfCoords n x * lowerOfCoords n y) := by
  rw [upperTriangularTimesLowerTriangularMatrixMultiplication, shapeProduct_apply,
    shapeMatrix_upper, shapeMatrix_lower]

/-- The coordinate tensor of the map is the library's `structuredProduct .upper .lower n n n`, with
its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_upperTriangularTimesLowerTriangularMatrixMultiplication (R : Type*)
    [CommRing R] (n : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * (n + 1) / 2)))
        (Pi.basisFun R (Fin (n * n)))
        (upperTriangularTimesLowerTriangularMatrixMultiplication R n) =
      fun i j o => structuredProduct .upper .lower n n n
        (Fin.cast (MatrixShape.dim_upper n).symm i)
        (Fin.cast (MatrixShape.dim_lower n).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
