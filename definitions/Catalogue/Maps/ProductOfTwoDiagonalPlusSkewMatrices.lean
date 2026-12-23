import Catalogue.Support.Matrices

/-! The product of two diagonal-plus-skew matrices: M000212 (Product of two diagonal-plus-skew
matrices). It is the bilinear map of the library's `structuredProduct .diagSkew .diagSkew`, with the
coordinates of the two factors indexed by their counts `n * (n + 1) / 2` and `n * (n + 1) / 2`, and
`productOfTwoDiagonalPlusSkewMatrices_apply` writes it as a product of matrices. -/

namespace Catalogue

open OpenTanuki

/-- The product `C := WW'` of a diagonal-plus-skew `n × n` matrix `W`, given by its entries `w_ij`
with `i ≤ j`, on and above the diagonal, in row-major order, so that `W_ii = w_ii`, `W_ij = w_ij`,
and `W_ji = -w_ij` for `i < j`, and a diagonal-plus-skew `n × n` matrix `W'`, given by its entries
`w'_ij` with `i ≤ j`, on and above the diagonal, in row-major order, so that `W'_ii = w'_ii`,
`W'_ij = w'_ij`, and `W'_ji = -w'_ij` for `i < j`: the entries `C_ik = ∑ j, W_ij W'_jk` in row-major
order. -/
def productOfTwoDiagonalPlusSkewMatrices (R : Type*)
    [CommRing R] (n : ℕ) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * (n + 1) / 2) → R) →ₗ[R] (Fin (n * n) → R) :=
  shapeProduct R .diagSkew .diagSkew n n n (MatrixShape.dim_diagSkew n)
    (MatrixShape.dim_diagSkew n)

/-- The map multiplies the matrix `W` with the coordinates `x` by the matrix `W'` with the
coordinates `y`. -/
theorem productOfTwoDiagonalPlusSkewMatrices_apply (R : Type*)
    [CommRing R] (n : ℕ) (x : Fin (n * (n + 1) / 2) → R) (y : Fin (n * (n + 1) / 2) → R) :
    productOfTwoDiagonalPlusSkewMatrices R n x y =
      vecOfMatrix (diagSkewOfCoords n x * diagSkewOfCoords n y) := by
  rw [productOfTwoDiagonalPlusSkewMatrices, shapeProduct_apply,
    shapeMatrix_diagSkew, shapeMatrix_diagSkew]

/-- The coordinate tensor of the map is the library's `structuredProduct .diagSkew .diagSkew n n n`,
with its first two modes indexed through the counts of coordinates. -/
theorem bilinearTensor_productOfTwoDiagonalPlusSkewMatrices (R : Type*)
    [CommRing R] (n : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin (n * (n + 1) / 2)))
        (Pi.basisFun R (Fin (n * n)))
        (productOfTwoDiagonalPlusSkewMatrices R n) =
      fun i j o => structuredProduct .diagSkew .diagSkew n n n
        (Fin.cast (MatrixShape.dim_diagSkew n).symm i)
        (Fin.cast (MatrixShape.dim_diagSkew n).symm j) o :=
  bilinearTensor_shapeProduct _ _ _ _ _ _ _

end Catalogue
