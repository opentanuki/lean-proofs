import Catalogue.Support.Matrices

/-! The product of two zero-diagonal skew-symmetric matrices: M000211 (Product of two zero-diagonal
skew-symmetric matrices). It is the bilinear map of the library's `structuredProduct .skew .skew`,
with the coordinates of the two factors indexed by their counts `n * (n - 1) / 2` and
`n * (n - 1) / 2`, and `productOfTwoZeroDiagonalSkewSymmetricMatrices_apply` writes it as a product
of matrices. The record asks for `n ≥ 2`; the definition also covers `n = 1`, where the
zero-diagonal skew-symmetric factor is zero. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := KK'` of a zero-diagonal skew-symmetric `n × n` matrix `K`, given by its
entries `κ_ij` with `i < j`, above the diagonal, in row-major order, so that `K_ij = κ_ij`,
`K_ji = -κ_ij`, and `K_ii = 0`, and a zero-diagonal skew-symmetric `n × n` matrix `K'`, given by its
entries `κ'_ij` with `i < j`, above the diagonal, in row-major order, so that `K'_ij = κ'_ij`,
`K'_ji = -κ'_ij`, and `K'_ii = 0`: the entries `C_ik = ∑ j, K_ij K'_jk` in row-major order. -/
def productOfTwoZeroDiagonalSkewSymmetricMatrices (R : Type*)
    [CommRing R] (n : ℕ) :
    (Fin (n * (n - 1) / 2) → R) →ₗ[R] (Fin (n * (n - 1) / 2) → R) →ₗ[R] (Fin (n * n) → R) :=
  shapeProduct R .skew .skew n n n (MatrixShape.dim_skew n)
    (MatrixShape.dim_skew n)

/-- The map multiplies the matrix `K` with the coordinates `x` by the matrix `K'` with the
coordinates `y`. -/
theorem productOfTwoZeroDiagonalSkewSymmetricMatrices_apply (R : Type*)
    [CommRing R] (n : ℕ) (x : Fin (n * (n - 1) / 2) → R) (y : Fin (n * (n - 1) / 2) → R) :
    productOfTwoZeroDiagonalSkewSymmetricMatrices R n x y =
      vecOfMatrix (skewOfCoords n x * skewOfCoords n y) := by
  rw [productOfTwoZeroDiagonalSkewSymmetricMatrices, shapeProduct_apply,
    shapeMatrix_skew, shapeMatrix_skew]

/-- The coordinate tensor of the map is the library's `structuredProduct .skew .skew n n n`, with
its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_productOfTwoZeroDiagonalSkewSymmetricMatrices (R : Type*)
    [CommRing R] (n : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n - 1) / 2))) (Pi.basisFun R (Fin (n * (n - 1) / 2)))
        (Pi.basisFun R (Fin (n * n)))
        (productOfTwoZeroDiagonalSkewSymmetricMatrices R n) =
      fun i j o => structuredProduct .skew .skew n n n
        (Fin.cast (MatrixShape.dim_skew n).symm i)
        (Fin.cast (MatrixShape.dim_skew n).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
